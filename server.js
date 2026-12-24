// Built by tools/build.py. Do not edit: change src/engine.js, src/room.js or server/worker.js instead.
// Tong-its rules engine + AI. Pure logic, no DOM. Works in the browser and in Node.
const TongitsEngine = (() => {
  'use strict';

  // ---------- cards ----------
  // id 0..51: suit = floor(id/13) (0 spades, 1 hearts, 2 diamonds, 3 clubs), rank = id%13+1 (1=A .. 13=K)
  const SUITS = ['♠', '♥', '♦', '♣'];
  const SUIT_NAMES = ['spades', 'hearts', 'diamonds', 'clubs'];
  const RANKS = ['', 'A', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K'];
  const RANK_NAMES = ['', 'Ace', 'Two', 'Three', 'Four', 'Five', 'Six', 'Seven', 'Eight', 'Nine', 'Ten', 'Jack', 'Queen', 'King'];
  const suit = c => Math.floor(c / 13);
  const rank = c => (c % 13) + 1;
  const value = c => Math.min(rank(c), 10);
  const isRed = c => suit(c) === 1 || suit(c) === 2;
  const label = c => RANKS[rank(c)] + SUITS[suit(c)];
  const longName = c => RANK_NAMES[rank(c)] + ' of ' + SUIT_NAMES[suit(c)];

  const DEFAULT_RULES = {
    ante: 10,               // each player adds this to the hits pot every round
    hitsNeeded: 2,          // wins in a row that take the pot
    sapawLock: true,        // a card that fits a meld on the table cannot be discarded
    specialIsHouse: true,   // four of a kind or a 5+ straight flush in hand counts as a house
    base: 10,               // practice chips per loser
    tongitsMult: 2,         // Tong-its win: each loser pays this many stakes
    fightLoserMult: 2,      // players who fought and lost pay double
    burnExtra: 1,           // burned (no house): a fee of this many hits pot entries, paid to the winner
    challengerWinsTie: true // in a fight, a challenger beats the caller on a tie
  };

  // ---------- rng ----------
  function mulberry32(seed) {
    let a = seed >>> 0;
    return () => {
      a = (a + 0x6D2B79F5) >>> 0;
      let t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  function shuffle(arr, rnd) {
    for (let i = arr.length - 1; i > 0; i--) {
      const j = Math.floor(rnd() * (i + 1));
      [arr[i], arr[j]] = [arr[j], arr[i]];
    }
    return arr;
  }
  const newDeck = () => Array.from({ length: 52 }, (_, i) => i);

  // ---------- melds ----------
  function meldType(cards) {
    if (!cards || cards.length < 3) return null;
    const r0 = rank(cards[0]);
    if (cards.length <= 4 && cards.every(c => rank(c) === r0)) return 'set';
    const s0 = suit(cards[0]);
    if (!cards.every(c => suit(c) === s0)) return null;
    const rs = cards.map(rank).sort((a, b) => a - b);
    for (let i = 1; i < rs.length; i++) if (rs[i] !== rs[i - 1] + 1) return null;
    return 'run'; // Ace is low only: A-2-3 is a run, Q-K-A is not
  }
  const isMeld = cards => meldType(cards) !== null;
  const sortMeld = cards => cards.slice().sort((a, b) => rank(a) - rank(b) || suit(a) - suit(b));
  const canLayOff = (meldCards, card) => isMeld(meldCards.concat([card]));
  const handValue = cards => cards.reduce((s, c) => s + value(c), 0);

  // Groups that pay extra when the winner still holds them in hand (secret)
  function bonusType(cards) {
    const t = meldType(cards);
    if (t === 'set' && cards.length === 4) return 'quads';
    if (t === 'run' && cards.length >= 5) return 'flush';
    return null;
  }

  // All melds that can be formed from a set of cards
  function candidateMelds(cards) {
    const out = [];
    const byRank = {};
    cards.forEach(c => (byRank[rank(c)] = byRank[rank(c)] || []).push(c));
    Object.values(byRank).forEach(g => {
      if (g.length >= 3) {
        if (g.length === 4) {
          out.push(g.slice());
          for (let skip = 0; skip < 4; skip++) out.push(g.filter((_, i) => i !== skip));
        } else out.push(g.slice());
      }
    });
    for (let s = 0; s < 4; s++) {
      const inSuit = cards.filter(c => suit(c) === s).sort((a, b) => rank(a) - rank(b));
      let i = 0;
      while (i < inSuit.length) {
        let j = i;
        while (j + 1 < inSuit.length && rank(inSuit[j + 1]) === rank(inSuit[j]) + 1) j++;
        for (let a = i; a <= j; a++) for (let b = a + 2; b <= j; b++) out.push(inSuit.slice(a, b + 1));
        i = j + 1;
      }
    }
    return out;
  }

  // Best split of a hand into melds + deadwood: lowest deadwood value, then most bonus groups
  // Puro: two cards that need one more to become a group. A pair, two in a row of one suit, or a gap of one in the same suit
  function isPuro(a, b) {
    return rank(a) === rank(b) || (suit(a) === suit(b) && Math.abs(rank(a) - rank(b)) <= 2);
  }
  // Splits cards into as many puro pairs as possible. On a tie, pairs and neighbours come before gaps
  function puroPairs(hand) {
    const memo = new Map();
    function solve(cards) {
      if (cards.length < 2) return { n: 0, q: 0, pairs: [] };
      const key = cards.join();
      if (memo.has(key)) return memo.get(key);
      const [a, ...rest] = cards;
      let best = solve(rest);
      rest.forEach((b, i) => {
        if (!isPuro(a, b)) return;
        const r = solve(rest.filter((_, j) => j !== i));
        const n = r.n + 1, q = r.q + (suit(a) === suit(b) && Math.abs(rank(a) - rank(b)) === 2 ? 0 : 1);
        if (n > best.n || (n === best.n && q > best.q)) best = { n, q, pairs: [[a, b]].concat(r.pairs) };
      });
      memo.set(key, best);
      return best;
    }
    const pairs = solve(hand.slice().sort((a, b) => a - b)).pairs;
    const used = new Set(pairs.flat());
    return { pairs, loose: hand.filter(c => !used.has(c)) };
  }

  function bestPartition(hand, bonusFirst = false) {
    const cards = hand.slice();
    const n = cards.length;
    const idx = new Map(cards.map((c, i) => [c, i]));
    const cands = candidateMelds(cards).map(m => ({ cards: m, bonus: bonusType(m) !== null, mask: m.reduce((s, c) => s | (1 << idx.get(c)), 0) }));
    const memo = new Map();
    function solve(mask) { // mask = cards still unassigned
      if (mask === 0) return { dw: 0, b: 0, melds: [] };
      if (memo.has(mask)) return memo.get(mask);
      let i = 0; while (!(mask & (1 << i))) i++;
      const rest = solve(mask & ~(1 << i));
      let best = { dw: rest.dw + value(cards[i]), b: rest.b, melds: rest.melds };
      for (const m of cands) {
        if (!(m.mask & (1 << i)) || (m.mask & mask) !== m.mask) continue;
        const r = solve(mask & ~m.mask);
        const b = r.b + (m.bonus ? 1 : 0);
        const better = bonusFirst ? b > best.b || (b === best.b && r.dw < best.dw) : r.dw < best.dw || (r.dw === best.dw && b > best.b);
        if (better) best = { dw: r.dw, b, melds: [m.cards].concat(r.melds) };
      }
      memo.set(mask, best);
      return best;
    }
    const res = solve(n ? (1 << n) - 1 : 0);
    const used = new Set(res.melds.flat());
    return { melds: res.melds, deadwood: cards.filter(c => !used.has(c)), value: res.dw };
  }
  const deadwoodValue = hand => bestPartition(hand).value;

  // ---------- game state ----------
  function createMatch(opts = {}) {
    const names = opts.names || ['You', 'Cardo', 'Tess'];
    return {
      rules: Object.assign({}, DEFAULT_RULES, opts.rules || {}),
      seed: opts.seed >>> 0 || ((Math.random() * 2 ** 32) >>> 0),
      round: 0,
      pot: 0, streak: { p: null, n: 0 },
      dealer: opts.dealer ?? 0,
      players: names.map((name, i) => ({ name, chips: opts.chips ?? 1000, hand: [], blocked: false, seat: i, wins: 0 })),
      melds: [], stock: [], discard: [], turn: 0, phase: 'idle', firstTurn: true,
      fight: null, result: null, log: [], lastStockDrawer: null, moves: 0
    };
  }

  // The online server passes its own random numbers, so nobody can work out the deck from a seed
  function startRound(st, rnd) {
    st.round++;
    rnd = rnd || mulberry32(st.seed + st.round * 7919);
    const deck = shuffle(newDeck(), rnd);
    st.players.forEach(p => { p.hand = []; p.blocked = false; });
    st.melds = []; st.discard = []; st.fight = null; st.result = null; st.log = []; st.moves = 0;
    st.lastStockDrawer = null;
    // dealer gets 13, others 12; 15 left in the stock
    for (let k = 0; k < 3; k++) {
      const p = (st.dealer + k) % 3;
      st.players[p].hand = deck.splice(0, k === 0 ? 13 : 12);
    }
    st.stock = deck;
    st.players.forEach(p => { p.chips -= st.rules.ante; st.pot += st.rules.ante; });
    st.turn = st.dealer;
    st.phase = 'play'; // dealer skips the draw on the first turn
    st.firstTurn = true;
    log(st, `Round ${st.round}. Dealer: ${st.players[st.dealer].name}, starting with 13 cards.`);
    return st;
  }

  function log(st, msg) { st.log.push(msg); if (st.log.length > 60) st.log.shift(); }
  const hasMeld = (st, p) => st.melds.some(m => m.owner === p);
  // A four of a kind or a 5+ card straight flush in hand is as good as a house:
  // the player can fight, win by Tong-its and is not burned, without melding anything
  const hasSpecial = hand => candidateMelds(hand).some(m => bonusType(m) !== null);
  const hasHouse = (st, p) => hasMeld(st, p) || (st.rules.specialIsHouse && hasSpecial(st.players[p].hand));
  const top = st => st.discard[st.discard.length - 1];
  const inHand = (st, p, cards) => cards.every(c => st.players[p].hand.includes(c)) && new Set(cards).size === cards.length;
  function removeFromHand(st, p, cards) { const h = st.players[p].hand; cards.forEach(c => h.splice(h.indexOf(c), 1)); }

  // Returns null if legal, else a short reason the player can read
  const allGrouped = hand => deadwoodValue(hand) === 0;
  function check(st, p, a) {
    if (st.phase === 'over') return 'The round is over.';
    if (a.type === 'respond') {
      if (st.phase !== 'fight') return 'No fight to answer.';
      if (!st.fight.pending.includes(p)) return 'You have already answered.';
      if (a.choice === 'fight' && !hasHouse(st, p)) return 'You need a meld on the table, a four of a kind or a straight flush to fight.';
      if (a.choice !== 'fight' && a.choice !== 'fold') return 'Choose fight or fold.';
      return null;
    }
    if (st.phase === 'fight') return 'Waiting for the fight to be answered.';
    if (p !== st.turn) return 'It is not your turn.';
    const P = st.players[p];
    switch (a.type) {
      case 'draw':
        if (st.phase !== 'start') return 'You have already drawn this turn.';
        if (!st.stock.length) return 'The stock is empty.';
        return null;
      case 'take': {
        if (st.phase !== 'start') return 'You have already drawn this turn.';
        if (!st.discard.length) return 'The discard pile is empty.';
        const cards = a.cards || [];
        if (cards.length < 2) return 'Select at least 2 cards from your hand that make a meld with the top discard.';
        if (!inHand(st, p, cards)) return 'Those cards are not in your hand.';
        if (!isMeld(cards.concat([top(st)]))) return `${label(top(st))} does not make a meld with the selected cards.`;
        return null;
      }
      case 'meld': {
        if (st.phase !== 'play') return 'Draw a card first.';
        const cards = a.cards || [];
        if (cards.length < 3) return 'A meld needs at least 3 cards.';
        if (!inHand(st, p, cards)) return 'Those cards are not in your hand.';
        if (!isMeld(cards)) return 'Not a valid meld: use 3–4 of a kind, or 3+ in a row of one suit.';
        return null;
      }
      case 'layoff': {
        if (st.phase !== 'play') return 'Draw a card first.';
        const m = st.melds[a.meld];
        if (!m) return 'Pick a meld on the table.';
        if (!inHand(st, p, [a.card])) return 'That card is not in your hand.';
        if (!canLayOff(m.cards, a.card)) return `${label(a.card)} does not fit that meld.`;
        return null;
      }
      case 'discard':
        if (st.phase !== 'play') return 'Draw a card first.';
        if (!inHand(st, p, [a.card])) return 'That card is not in your hand.';
        if (st.rules.sapawLock && layoffTargets(st, a.card).length) return `${label(a.card)} fits a meld on the table (sapaw), so it can’t be discarded.`;
        return null;
      case 'tongits':
        if (st.phase !== 'play') return 'Draw a card first.';
        if (!hasHouse(st, p)) return 'You need a house: lay down one meld first.';
        if (!allGrouped(P.hand)) return 'Every card in your hand must be part of a group.';
        return null;
      case 'callFight':
        if (st.phase !== 'start') return 'Call a fight at the start of your turn, before drawing.';
        if (!hasHouse(st, p)) return 'You need a meld on the table, a four of a kind or a straight flush to call a fight.';
        if (P.blocked) return 'Someone laid off on your meld, so you cannot call a fight this turn.';
        return null;
    }
    return 'Unknown action.';
  }

  function apply(st, p, a) {
    const err = check(st, p, a);
    if (err) throw new Error(err);
    const P = st.players[p];
    st.moves++;
    switch (a.type) {
      case 'draw': {
        const c = st.stock.pop();
        P.hand.push(c);
        if (!st.stock.length) st.lastStockDrawer = p;
        st.phase = 'play';
        log(st, `${P.name} drew from the stock.`);
        break;
      }
      case 'take': {
        const c = st.discard.pop();
        removeFromHand(st, p, a.cards);
        const cards = sortMeld(a.cards.concat([c]));
        st.melds.push({ owner: p, cards, type: meldType(cards) });
        st.phase = 'play';
        log(st, `${P.name} took ${label(c)} and melded ${cards.map(label).join(' ')}.`);
        afterHandChange(st, p);
        break;
      }
      case 'meld': {
        removeFromHand(st, p, a.cards);
        const cards = sortMeld(a.cards);
        st.melds.push({ owner: p, cards, type: meldType(cards) });
        log(st, `${P.name} melded ${cards.map(label).join(' ')}.`);
        afterHandChange(st, p);
        break;
      }
      case 'layoff': {
        const m = st.melds[a.meld];
        removeFromHand(st, p, [a.card]);
        m.cards = sortMeld(m.cards.concat([a.card]));
        if (m.owner !== p) st.players[m.owner].blocked = true;
        log(st, `${P.name} laid off ${label(a.card)} on ${m.owner === p ? 'own' : (st.players[m.owner].name === 'You' ? 'your' : st.players[m.owner].name + '’s')} meld.`);
        afterHandChange(st, p);
        break;
      }
      case 'discard': {
        removeFromHand(st, p, [a.card]);
        st.discard.push(a.card);
        log(st, `${P.name} discarded ${label(a.card)}.`);
        // with a house, groups still in hand are secret and do not need to be laid down
        if (hasHouse(st, p) && allGrouped(P.hand)) { endTongits(st, p); break; }
        P.blocked = false;
        st.firstTurn = false;
        if (!st.stock.length) { endStockOut(st); break; }
        st.turn = (p + 1) % 3;
        st.phase = 'start';
        break;
      }
      case 'tongits': endTongits(st, p); break;
      case 'callFight': {
        const others = [1, 2].map(k => (p + k) % 3);
        st.fight = { caller: p, responses: {}, pending: [] };
        others.forEach(o => {
          if (hasHouse(st, o)) st.fight.pending.push(o);
          else st.fight.responses[o] = 'burned';
        });
        st.phase = 'fight';
        log(st, `${P.name} called a fight!`);
        if (!st.fight.pending.length) resolveFight(st);
        break;
      }
      case 'respond': {
        st.fight.pending = st.fight.pending.filter(x => x !== p);
        st.fight.responses[p] = a.choice;
        log(st, `${P.name}: ${a.choice === 'fight' ? 'fight' : 'fold'}.`);
        if (!st.fight.pending.length) resolveFight(st);
        break;
      }
    }
    return st;
  }

  function afterHandChange(st, p) {
    if (!st.players[p].hand.length) endTongits(st, p);
  }

  // What the winner's hidden cards are worth: each loser pays `each`
  function secretBonus(st, p) {
    const hand = st.players[p].hand, R = st.rules;
    const groups = bestPartition(hand, true).melds.filter(m => bonusType(m)).map(m => ({ type: bonusType(m), cards: sortMeld(m), amount: R.ante }));
    const aces = hand.filter(c => rank(c) === 1);
    return { groups, aces, acesAmount: aces.length * R.base, each: groups.length * R.ante + aces.length * R.base };
  }

  function settle(st, winner, kind, multFor, extra) {
    const R = st.rules;
    const bonus = secretBonus(st, winner);
    const pays = {};
    let total = 0;
    st.players.forEach((P, i) => {
      if (i === winner) return;
      const burned = !hasHouse(st, i);
      const normal = R.base * multFor(i), burnFee = burned ? R.ante * R.burnExtra : 0;
      const amt = normal + burnFee + bonus.each;
      pays[i] = { amount: amt, burned, normal, burnFee, bonus: bonus.each };
      P.chips -= amt; total += amt;
    });
    st.players[winner].chips += total;
    st.players[winner].wins++;
    if (bonus.each) log(st, `Secret bonus for ${st.players[winner].name}: +${bonus.each} from each player.`);
    // hits: two wins in a row take the pot, then the count starts over
    st.streak = st.streak.p === winner ? { p: winner, n: st.streak.n + 1 } : { p: winner, n: 1 };
    let hit = 0;
    if (st.streak.n >= R.hitsNeeded) {
      hit = st.pot; st.pot = 0; st.players[winner].chips += hit;
      st.streak = { p: null, n: 0 };
      log(st, `Hits! ${st.players[winner].name} won ${R.hitsNeeded} in a row: +${hit} from the pot.`);
    }
    st.result = Object.assign({
      winner, kind, pays, total, hit, bonus,
      deadwood: st.players.map(P => deadwoodValue(P.hand)),
      hands: st.players.map(P => P.hand.slice())
    }, extra || {});
    st.phase = 'over';
    st.dealer = winner; // winner deals next round
  }

  function endTongits(st, p) {
    log(st, `Tong-its! ${st.players[p].name}: ${st.players[p].hand.length ? 'every card grouped' : 'no cards left'}.`);
    settle(st, p, 'tongits', () => st.rules.tongitsMult);
  }

  // Lowest deadwood wins; ties go to `tieOrder` order
  function lowest(st, contenders, tieOrder) {
    const dw = contenders.map(i => ({ i, v: deadwoodValue(st.players[i].hand) }));
    const min = Math.min(...dw.map(d => d.v));
    const tied = dw.filter(d => d.v === min).map(d => d.i);
    return tieOrder.find(i => tied.includes(i));
  }

  function resolveFight(st) {
    const f = st.fight, c = f.caller;
    const fighters = [1, 2].map(k => (c + k) % 3).filter(i => f.responses[i] === 'fight');
    const contenders = [c].concat(fighters);
    const tieOrder = st.rules.challengerWinsTie ? fighters.concat([c]) : [c].concat(fighters);
    const winner = fighters.length ? lowest(st, contenders, tieOrder) : c;
    log(st, fighters.length ? `Fight won by ${st.players[winner].name}.` : `Nobody fought, so the caller ${st.players[c].name} wins.`);
    settle(st, winner, 'fight', i => (contenders.includes(i) ? st.rules.fightLoserMult : 1), { caller: c, responses: Object.assign({}, f.responses) });
  }

  function endStockOut(st) {
    const order = [0, 1, 2].map(k => (st.lastStockDrawer + k) % 3);
    let contenders = order.filter(i => hasHouse(st, i));
    if (!contenders.length) contenders = order;
    const winner = lowest(st, contenders, order);
    log(st, `The stock ran out. Lowest hand: ${st.players[winner].name}.`);
    settle(st, winner, 'stock', () => 1);
  }

  // ---------- helpers for the UI ----------
  function layoffTargets(st, card) {
    return st.melds.map((m, i) => (canLayOff(m.cards, card) ? i : -1)).filter(i => i >= 0);
  }
  // Pairs of hand cards that would let player p take the top discard
  function takeOptions(st, p) {
    if (!st.discard.length) return [];
    const t = top(st);
    return candidateMelds(st.players[p].hand.concat([t])).filter(m => m.includes(t) && m.length >= 3).map(m => m.filter(c => c !== t));
  }

  // ---------- AI ----------
  // Uses only its own hand plus public information (melds, discards, hand sizes).
  const LEVELS = {
    easy:   { callAt: 4,  fightAt: 6,  noise: 6, takeGain: 6 },
    normal: { callAt: 8,  fightAt: 9,  noise: 1.5, takeGain: 3 },
    hard:   { callAt: 10, fightAt: 11, noise: 0, takeGain: 1 }
  };

  function seenCards(st) { // public: discards + melds
    return new Set(st.discard.concat(...st.melds.map(m => m.cards)));
  }

  function discardChoice(st, p, level, rnd) {
    const L = LEVELS[level] || LEVELS.normal;
    const hand = st.players[p].hand;
    const part = bestPartition(hand);
    const legal = c => !st.rules.sapawLock || !layoffTargets(st, c).length;
    let pool = part.deadwood.filter(legal);
    if (!pool.length) pool = hand.filter(legal);
    if (!pool.length) return null;
    const seen = level === 'hard' ? seenCards(st) : new Set();
    const live = c => !seen.has(c);
    let best = null, bestScore = -Infinity;
    for (const c of pool) {
      let keep = 0;
      for (const o of pool) {
        if (o === c) continue;
        if (rank(o) === rank(c)) { // pair: needs one of the 2 other cards of this rank
          const outs = [0, 1, 2, 3].map(s => s * 13 + rank(c) - 1).filter(x => x !== c && x !== o && live(x)).length;
          keep += outs ? 3 + outs * 1.5 : 0;
        } else if (suit(o) === suit(c) && Math.abs(rank(o) - rank(c)) <= 2) {
          const lo = Math.min(rank(o), rank(c)), hi = Math.max(rank(o), rank(c));
          const needs = hi - lo === 1 ? [lo - 1, hi + 1] : [lo + 1];
          const outs = needs.filter(r => r >= 1 && r <= 13).map(r => suit(c) * 13 + r - 1).filter(live).length;
          keep += outs ? 2 + outs * 1.5 : 0;
        }
      }
      // feeding: the next player could take a card that fits public melds' neighbours less often; mild penalty
      const fitsTable = layoffTargets(st, c).length ? 2 : 0;
      const score = value(c) * 1.2 - keep - fitsTable + (L.noise ? rnd() * L.noise : 0);
      if (score > bestScore) { bestScore = score; best = c; }
    }
    return best;
  }

  function chooseAction(st, p, level = 'normal', rnd = Math.random) {
    const L = LEVELS[level] || LEVELS.normal;
    const P = st.players[p];
    if (st.phase === 'fight') {
      if (!st.fight.pending.includes(p)) return null;
      if (!hasHouse(st, p)) return { type: 'respond', choice: 'fold' };
      const dw = deadwoodValue(P.hand);
      const callerCards = st.players[st.fight.caller].hand.length;
      let at = L.fightAt + (level === 'hard' ? Math.max(0, callerCards - 3) * 1.5 : 0);
      return { type: 'respond', choice: dw <= at ? 'fight' : 'fold' };
    }
    if (p !== st.turn || st.phase === 'over') return null;

    if (st.phase === 'start') {
      if (!check(st, p, { type: 'callFight' })) {
        const dw = deadwoodValue(P.hand);
        const oppMin = Math.min(...[1, 2].map(k => st.players[(p + k) % 3].hand.length));
        const at = L.callAt - (level === 'hard' && oppMin <= 3 ? 4 : 0);
        if (dw <= at) return { type: 'callFight' };
      }
      // take the discard if it makes a meld and helps enough
      const opts = takeOptions(st, p);
      if (opts.length) {
        const now = deadwoodValue(P.hand);
        let bestOpt = null, bestDw = Infinity;
        for (const o of opts) {
          const rest = P.hand.filter(c => !o.includes(c));
          const dw = deadwoodValue(rest);
          if (dw < bestDw) { bestDw = dw; bestOpt = o; }
        }
        // after taking, a discard is still required, so compare to now minus typical discard
        const gain = now - bestDw;
        if (gain >= L.takeGain || !st.stock.length) return { type: 'take', cards: bestOpt };
      }
      return { type: 'draw' };
    }

    // play phase: expose melds, lay off deadwood, then discard
    const part = bestPartition(P.hand);
    if (!check(st, p, { type: 'tongits' })) return { type: 'tongits' };
    // first meld is the house; after that normal and hard keep the rest secret
    if (part.melds.length && (!hasHouse(st, p) || level === 'easy')) {
      // keep groups that pay a secret bonus hidden if another one can be the house
      const cost = m => (bonusType(m) ? 10 : 0) + m.filter(c => rank(c) === 1).length;
      return { type: 'meld', cards: part.melds.slice().sort((a, b) => cost(a) - cost(b))[0] };
    }
    for (const c of part.deadwood) {
      const t = layoffTargets(st, c);
      if (t.length) {
        const other = t.find(i => st.melds[i].owner !== p); // laying on others also blocks their fight call
        return { type: 'layoff', card: c, meld: other ?? t[0] };
      }
    }
    const out = discardChoice(st, p, level, rnd);
    if (out === null) return { type: 'layoff', card: P.hand[0], meld: layoffTargets(st, P.hand[0])[0] };
    return { type: 'discard', card: out };
  }

  return {
    SUITS, RANKS, DEFAULT_RULES, LEVELS,
    suit, rank, value, isRed, label, longName,
    mulberry32, shuffle, newDeck,
    meldType, bonusType, secretBonus, isMeld, sortMeld, canLayOff, handValue, candidateMelds, bestPartition, isPuro, puroPairs, deadwoodValue,
    createMatch, startRound, check, apply, hasMeld, hasHouse, hasSpecial, top, layoffTargets, takeOptions, chooseAction
  };
})();
// One online table with three seats. Pure logic: no network and no clock of its own, so the server, the tests
// and the preview all run the same code. The room deals, checks every move and never sends anyone another player's cards.
//
// host = { now(), send(seat, msg), wake(time or null), save(data or null), alive(seat), random() }
const TongitsRoom = (E => {
  'use strict';
  const AWAY = 30e3;          // a player who is gone this long is played by the computer until they return
  const TURN = 30e3, FIGHT = 15e3; // time for a whole turn, and to answer a fight. After that the computer does it
  const MISSED = 2;           // this many missed turns in a row: the player counts as away until they touch the screen
  const GRACE = 600;          // for slow connections
  const LOBBY_KEEP = 10 * 60e3; // before the match, a seat is kept this long (people leave the page to send the link)
  const ROOM_KEEP = 24 * 3600e3; // an abandoned room disappears after a day
  const BOT = 1000, DEAL = 2200, NEXT = 10e3; // NEXT: how long the results stay
  const BOTS = ['Cardo', 'Tess', 'Lito'];
  const CODE = /^[A-HJ-NP-Z2-9]{5}$/; // no I, O, 0 or 1: they look alike
  const int = (v, lo, hi, d) => (Number.isFinite(+v) ? Math.min(hi, Math.max(lo, Math.round(+v))) : d);
  const cleanName = n => String(n ?? '').replace(/[\u0000-\u001f\u007f-\u009f\u200b-\u200f\u2028-\u202e\u2060-\u206f<>]/g, '').replace(/\s+/g, ' ').trim().slice(0, 12).trim();
  const startChips = (base, ante) => Math.max(1000, base * 100, ante * 20);

  class Room {
    constructor(host, data) { this.h = host; this.d = data || null; }
    get exists() { return !!this.d; }

    // ---------- coming and going ----------
    // Returns { seat } or { error }
    join(m, code) {
      const now = this.h.now(), token = String(m.token || '');
      if (token.length < 16 || token.length > 64) return { error: 'Please update the game and try again.' };
      if (!this.d) {
        if (!m.create) return { error: 'There is no room with that code.' };
        this.d = { code, base: int(m.base, 1, 1000, 10), ante: Math.round(int(m.ante, 5, 5000, 50) / 5) * 5, host: 0, seats: [null, null, null], S: null, ready: [], movedAt: now, auto: null, dealt: 0, ends: 0 };
      } else if (m.create) return { taken: true };
      const d = this.d;
      let i = d.seats.findIndex(s => s && s.token === token);
      if (i >= 0) { // the same person again
        Object.assign(d.seats[i], { on: true, since: now }); this.here(i);
      } else {
        i = d.seats.findIndex(s => !s);
        if (i < 0) i = d.seats.findIndex(s => s.kind === 'bot'); // a friend takes the computer's place, also during a match
        if (i < 0) return { error: 'This room is full.' };
        d.seats[i] = { kind: 'human', name: this.freeName(cleanName(m.name) || 'Player', i), token, on: true, since: now };
        if (d.S) { d.S.players[i].name = d.seats[i].name; d.movedAt = now; }
        if (!d.seats[d.host] || d.seats[d.host].kind !== 'human') d.host = i;
      }
      return { seat: i };
    }
    freeName(name, i) {
      if (/^you$/i.test(name)) name = 'Player';
      const used = this.d.seats.filter((s, k) => s && k !== i).map(s => s.name.toLowerCase());
      let n = name, k = 2;
      while (used.includes(n.toLowerCase())) n = name.slice(0, 10) + ' ' + k++;
      return n;
    }
    addBot(i) { this.d.seats[i] = { kind: 'bot', name: this.freeName(BOTS.find(b => !this.d.seats.some((s, k) => s && k !== i && s.name === b)) || 'Computer', i), on: true, since: this.h.now() }; }
    gone(i) { const s = this.d && this.d.seats[i]; if (s && s.kind === 'human' && s.on) { s.on = false; s.since = this.h.now(); this.sync(); } }
    leave(i) {
      const d = this.d; if (!d || !d.seats[i]) return;
      if (d.S) { d.seats[i] = null; this.addBot(i); d.S.players[i].name = d.seats[i].name; d.movedAt = this.h.now(); }
      else d.seats[i] = null;
      d.ready = d.ready.filter(x => x !== i); if (d.auto === i) d.auto = null;
      const next = d.seats.findIndex(s => s && s.kind === 'human' && s.on), any = next >= 0 ? next : d.seats.findIndex(s => s && s.kind === 'human');
      if (any < 0) { this.d = null; this.h.save(null); this.h.wake(null); return; }
      if (d.host === i) d.host = any;
      this.checkReady(); this.sync();
    }
    // If the creator is away, anyone at the table may act for them, so nobody gets stuck
    isHost(i) { const d = this.d, h = d.seats[d.host]; return i === d.host || !h || !h.on; }

    // ---------- messages from a player ----------
    message(i, m) {
      const d = this.d, s = d && d.seats[i]; if (!s || s.kind !== 'human' || !m) return;
      const fail = t => this.h.send(i, { t: 'err', m: t });
      if (m.t === 'leave') return this.leave(i);
      if (m.t === 'here') { if (s.idle) { this.here(i); this.sync(); } return; }
      if (!d.S) { // waiting room
        const k = int(m.seat, 0, 2, -1);
        if (m.t === 'bot' || m.t === 'nobot' || m.t === 'start') {
          if (!this.isHost(i)) return fail('Only the person who made the room can do that.');
          if (m.t === 'bot' && k >= 0 && !d.seats[k]) this.addBot(k);
          else if (m.t === 'nobot' && k >= 0 && d.seats[k] && d.seats[k].kind === 'bot') d.seats[k] = null;
          else if (m.t === 'start') {
            if (!d.seats.every(Boolean)) return fail('You need three players. Add a computer player to an empty seat.');
            d.S = E.createMatch({ names: d.seats.map(x => x.name), dealer: Math.floor(this.h.random() * 3), chips: startChips(d.base, d.ante), rules: { base: d.base, ante: d.ante }, seed: 1 });
            return this.deal();
          }
          this.sync();
        }
        return;
      }
      if (m.t === 'act') {
        const a = this.cleanAction(m.a), err = a ? E.check(d.S, i, a) : 'That move is not possible.';
        if (err) return fail(err);
        if (d.auto === i) d.auto = null;
        s.idle = false; s.missed = 0;
        return this.play(i, a);
      }
      if (m.t === 'next' && d.S.phase === 'over' && !d.ready.includes(i)) {
        s.idle = false; s.missed = 0; d.ready.push(i);
        if (!this.checkReady()) this.sync();
      }
    }
    // Rebuilds the action from scratch, so nothing unexpected reaches the rules
    cleanAction(a) {
      const card = c => Number.isInteger(c) && c >= 0 && c < 52;
      if (!a || typeof a !== 'object') return null;
      switch (a.type) {
        case 'draw': case 'tongits': case 'callFight': return { type: a.type };
        case 'take': case 'meld': return Array.isArray(a.cards) && a.cards.length <= 13 && a.cards.every(card) ? { type: a.type, cards: a.cards.slice() } : null;
        case 'discard': return card(a.card) ? { type: 'discard', card: a.card } : null;
        case 'layoff': return card(a.card) && Number.isInteger(a.meld) && a.meld >= 0 ? { type: 'layoff', card: a.card, meld: a.meld } : null;
        case 'respond': return { type: 'respond', choice: a.choice === 'fight' ? 'fight' : 'fold' };
      }
      return null;
    }

    // Someone who was away is back: they get a fresh turn, or the next round starts soon
    here(i) {
      const d = this.d, s = d.seats[i], now = this.h.now(), was = s.idle || d.auto === i;
      s.idle = false; s.missed = 0; if (d.auto === i) d.auto = null;
      if (!d.S || !was) return;
      if (d.S.phase === 'over') d.ends = Math.max(d.ends, now + 3000);
      else if (this.actors().includes(i)) { d.movedAt = now; d.ends = now + (d.S.phase === 'fight' ? FIGHT : TURN); }
    }

    // ---------- the match ----------
    deal() {
      const d = this.d, S = d.S, add = startChips(d.base, d.ante), broke = [];
      S.players.forEach((P, i) => { if (P.chips < d.ante) { broke.push(i); while (P.chips < d.ante) P.chips += add; } });
      E.startRound(S, () => this.h.random());
      broke.forEach(i => S.log.push(`${S.players[i].name} ran out of chips: +${add} new practice chips.`));
      d.ready = []; d.auto = null; d.movedAt = this.h.now(); d.dealt = 1; d.ends = d.movedAt + DEAL + TURN;
      this.sync({ start: true, broke, add });
    }
    play(i, a) {
      const d = this.d, before = d.S.turn;
      E.apply(d.S, i, a);
      d.movedAt = this.h.now(); d.dealt = 0;
      if (d.S.turn !== before || d.S.phase === 'over' || d.S.phase === 'fight') d.auto = null;
      if (d.S.phase === 'over') d.ends = d.movedAt + (d.S.result.hit ? 2100 : 950) + NEXT;
      else if (d.S.phase === 'fight') { if (a.type === 'callFight') d.ends = d.movedAt + FIGHT; }
      else if (d.S.turn !== before) d.ends = d.movedAt + TURN;
      this.sync({ p: i, a });
    }
    // The next round starts by itself when the time is up, or as soon as everyone who is here is ready
    checkReady() {
      const d = this.d; if (!d || !d.S || d.S.phase !== 'over' || !d.ready.length) return false;
      const here = d.seats.map((s, i) => i).filter(i => d.seats[i].kind === 'human' && d.seats[i].on && !d.seats[i].idle);
      if (!here.every(i => d.ready.includes(i))) return false;
      this.deal(); return true;
    }
    actors() { const S = this.d.S; return !S || S.phase === 'over' ? [] : S.phase === 'fight' ? S.fight.pending.slice() : [S.turn]; }

    // When something has to happen without a player: returns { at, run }
    due() {
      const d = this.d; if (!d) return null;
      const people = d.seats.filter(s => s && s.kind === 'human'), here = people.filter(s => s.on);
      const jobs = [];
      if (!here.length) {
        const since = Math.max(0, ...people.map(s => s.since));
        return { at: since + (d.S ? ROOM_KEEP : LOBBY_KEEP), run: () => { this.d = null; this.h.save(null); } };
      }
      if (!d.S) d.seats.forEach((s, i) => { if (s && s.kind === 'human' && !s.on) jobs.push({ at: s.since + LOBBY_KEEP, run: () => this.leave(i) }); });
      else if (d.S.phase === 'over') { if (here.some(s => !s.idle)) jobs.push({ at: d.ends || 0, run: () => this.deal() }); } // nobody watching: wait
      else for (const i of this.actors()) {
        const s = d.seats[i], start = d.movedAt + (d.dealt ? DEAL : BOT);
        const auto = () => this.play(i, E.chooseAction(d.S, i, 'normal', () => this.h.random()));
        if (s.kind === 'bot') jobs.push({ at: start, run: auto });
        else if (d.auto === i || s.idle) jobs.push({ at: start, run: () => { d.auto = i; auto(); } });
        else if (!s.on) jobs.push({ at: Math.max(start, Math.min(s.since + AWAY, d.ends || 0)), run: () => { d.auto = i; auto(); } });
        else jobs.push({ at: (d.ends || d.movedAt + TURN) + GRACE, run: () => { // time is up
          if (!this.h.alive(i)) { s.on = false; s.since = this.h.now() - AWAY; } // the phone vanished without saying goodbye
          else { s.missed = (s.missed || 0) + 1; s.idle = s.missed >= MISSED; }
          d.auto = i; auto();
        } });
      }
      return jobs.sort((a, b) => a.at - b.at)[0] || null;
    }
    tick() { const j = this.due(); if (j && this.h.now() >= j.at - 5) j.run(); else this.plan(); }
    plan() { const j = this.due(); this.h.wake(j ? j.at : null); if (this.d) this.h.save(this.d); }

    // ---------- what each player gets to see ----------
    view(v) {
      const S = this.d.S; if (!S) return null;
      const at = i => (i === null || i === undefined ? i : (i - v + 3) % 3), over = S.phase === 'over', order = [0, 1, 2].map(k => (v + k) % 3);
      const keys = o => Object.fromEntries(Object.entries(o).map(([k, x]) => [at(+k), x]));
      const hide = a => a.map(() => null);
      const R = S.result;
      return {
        rules: S.rules, round: S.round, pot: S.pot, streak: { p: at(S.streak.p), n: S.streak.n }, dealer: at(S.dealer), turn: at(S.turn), phase: S.phase, firstTurn: S.firstTurn, moves: S.moves,
        players: order.map((i, k) => { const P = S.players[i]; return { name: k ? P.name : 'You', chips: P.chips, blocked: P.blocked, wins: P.wins, seat: k, hand: k && !over ? hide(P.hand) : P.hand.slice() }; }),
        melds: S.melds.map(m => ({ owner: at(m.owner), cards: m.cards.slice(), type: m.type })),
        stock: hide(S.stock), discard: S.discard.map((c, i) => (i >= S.discard.length - 2 ? c : null)),
        fight: S.fight && { caller: at(S.fight.caller), responses: keys(S.fight.responses), pending: S.fight.pending.map(at).sort((a, b) => a - b) },
        result: R && Object.assign({}, R, { winner: at(R.winner), pays: keys(R.pays), deadwood: order.map(i => R.deadwood[i]), hands: order.map(i => R.hands[i]) }, R.responses ? { caller: at(R.caller), responses: keys(R.responses) } : {}),
        log: S.log.slice(-30)
      };
    }
    roomFor(v) {
      const d = this.d, at = i => (i - v + 3) % 3;
      return { code: d.code, base: d.base, ante: d.ante, host: at(d.host), boss: this.isHost(v), playing: !!d.S, ready: d.ready.map(at), idle: !!d.seats[v].idle, clock: d.S ? { left: Math.max(0, d.ends - this.h.now()), total: d.S.phase === 'over' ? NEXT : d.S.phase === 'fight' ? FIGHT : TURN } : null, seats: [0, 1, 2].map(k => { const i = (v + k) % 3, s = d.seats[i]; return s && { kind: s.kind, name: s.name, on: s.on && !s.idle, seat: i }; }).map((s, k) => s || { kind: null, seat: (v + k) % 3 }) };
    }
    sync(ev, only) {
      const d = this.d; if (!d) return;
      d.seats.forEach((s, v) => {
        if (!s || s.kind !== 'human' || !s.on || (only !== undefined && only !== v)) return;
        const at = i => (i - v + 3) % 3;
        this.h.send(v, { t: 'sync', room: this.roomFor(v), s: this.view(v), ev: !ev ? null : ev.start ? { start: true, broke: ev.broke.map(at), add: ev.add } : { p: at(ev.p), a: ev.a } });
      });
      this.plan();
    }
  }
  return { Room, CODE, cleanName, startChips };
})(TongitsEngine);
// Tong-its online server for Cloudflare Workers. Built into one file (server.js) by tools/build.py, together with the rules and the room.
// Each room code has its own Durable Object, which sleeps when nothing happens.
class TongitsTable {
  constructor(ctx, env) {
    this.ctx = ctx;
    this.rate = new Map();
    ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair('ping', 'pong')); // keeps the line alive without waking the room
    ctx.blockConcurrencyWhile(async () => { this.room = new TongitsRoom.Room(this.host(), await ctx.storage.get('room')); });
  }
  sockets(seat) { return this.ctx.getWebSockets().filter(w => (w.deserializeAttachment() || {}).seat === seat); }
  host() {
    return {
      now: () => Date.now(),
      random: () => { const a = new Uint32Array(1); crypto.getRandomValues(a); return a[0] / 4294967296; },
      send: (seat, m) => { const t = JSON.stringify(m); this.sockets(seat).forEach(w => { try { w.send(t); } catch (e) {} }); },
      alive: seat => this.sockets(seat).some(w => { const t = this.ctx.getWebSocketAutoResponseTimestamp(w); return Date.now() - Math.max(t ? +t : 0, w.deserializeAttachment().at) < 30e3; }),
      wake: t => { t === null ? this.ctx.storage.deleteAlarm() : this.ctx.storage.setAlarm(Math.max(t, Date.now() + 1)); },
      save: d => { d ? this.ctx.storage.put('room', d) : this.ctx.storage.deleteAll(); }
    };
  }
  async fetch(req) {
    const code = new URL(req.url).pathname.split('/').pop();
    if (this.ctx.getWebSockets().length > 12) return new Response('Too many connections', { status: 429 });
    const [client, server] = Object.values(new WebSocketPair());
    this.ctx.acceptWebSocket(server);
    server.serializeAttachment({ seat: null, code, at: Date.now() });
    return new Response(null, { status: 101, webSocket: client });
  }
  async webSocketMessage(ws, text) {
    if (typeof text !== 'string' || text.length > 2000 || this.tooFast(ws)) return ws.close(4008, 'Too many messages');
    let m; try { m = JSON.parse(text); } catch (e) { return; }
    if (!m || typeof m !== 'object') return;
    const at = ws.deserializeAttachment();
    if (at.seat === null) {
      if (m.t !== 'join') return;
      const r = this.room.join(m, at.code);
      if (r.taken) return ws.close(4009, 'taken');
      if (r.error) return ws.close(4004, r.error);
      this.sockets(r.seat).forEach(w => { w.serializeAttachment({ seat: null, code: at.code, at: 0 }); w.close(4001, 'Opened somewhere else'); });
      ws.serializeAttachment({ seat: r.seat, code: at.code, at: Date.now() });
      this.room.sync();
      return;
    }
    this.room.message(at.seat, m);
    if (m.t === 'leave') { ws.serializeAttachment({ seat: null, code: at.code, at: 0 }); ws.close(1000, 'bye'); }
  }
  tooFast(ws) { const s = Math.floor(Date.now() / 1000), r = this.rate.get(ws); if (!r || r.s !== s) { this.rate.set(ws, { s, n: 1 }); return false; } return ++r.n > 20; }
  lost(ws) { this.rate.delete(ws); const { seat } = ws.deserializeAttachment() || {}; if (seat !== null && seat !== undefined && !this.sockets(seat).some(w => w !== ws && w.readyState === 1)) { ws.serializeAttachment({ seat: null, at: 0 }); this.room.gone(seat); } }
  async webSocketClose(ws) { this.lost(ws); try { ws.close(); } catch (e) {} }
  async webSocketError(ws) { this.lost(ws); }
  async alarm() { this.room.tick(); }
}
const worker = {
  async fetch(req, env) {
    const m = new URL(req.url).pathname.match(/^\/room\/([A-Z0-9]{5})$/);
    if (m && TongitsRoom.CODE.test(m[1]) && req.headers.get('Upgrade') === 'websocket') return env.TABLES.get(env.TABLES.idFromName(m[1])).fetch(req);
    return new Response('The Tong-its server is running (v2.1).', { headers: { 'content-type': 'text/plain; charset=utf-8' } });
  }
};
export { TongitsTable };
export default worker;
