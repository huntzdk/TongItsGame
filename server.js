// Built by tools/build.py. Do not edit: change src/engine.js, src/pusoy.js, src/room.js or server/worker.js instead.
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
    laban: null, tongits: null, ace: null, special: null, // online tables can set each payment. null: worked out from the stake and the hits pot entry
    noDebt: false,          // online: nobody pays more than they have, and the winner gets what is left
    burnExtra: 1,           // burned (no house): a fee of this many hits pot entries, paid to the winner
    challengerWinsTie: true // in a fight, a challenger beats the caller on a tie
  };

  // Every payment of a table in one place
  const amounts = R => ({ entry: R.ante, win: R.base, laban: R.laban ?? R.base * (R.fightLoserMult ?? 2), tongits: R.tongits ?? R.base * (R.tongitsMult ?? 2), ace: R.ace ?? R.base, special: R.special ?? R.ante, burned: R.ante * (R.burnExtra ?? 1) });
  // Coins needed to sit down at an online table: enough for two unlucky rounds, rounded up to 50.
  // Unlucky: the entry, the highest payment, burned, two aces and one special secret
  const badRound = R => { const A = amounts(R); return A.entry + Math.max(A.win, A.laban, A.tongits) + A.burned + A.ace * 2 + A.special; };
  const minCoins = R => Math.ceil(badRound(R) * 2 / 50) * 50;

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
    const names = opts.names || ['You', 'Cardo', 'Birut'];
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
    st.players.forEach(p => { p.hand = []; p.blocked = false; p.turns = 0; });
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
  // the player can fight back, win by Tong-its and is not burned, without melding anything. Calling a fight needs a meld on the table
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
        if (!hasMeld(st, p)) return hasHouse(st, p) ? 'Lay down a meld first to call a fight. With only a secret group you can fight back when someone else calls.' : 'You need a meld on the table to call a fight.';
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
        if (rank(a.card) === 1) m.aces = (m.aces || []).concat([a.card]); // pays the owner of the meld like a pocket ace
        if (m.owner !== p) st.players[m.owner].blocked = true;
        log(st, `${P.name} laid off ${label(a.card)} on ${m.owner === p ? 'own' : (st.players[m.owner].name === 'You' ? 'your' : st.players[m.owner].name + '’s')} meld.${rank(a.card) === 1 ? ' The ace counts as a special card.' : ''}`);
        afterHandChange(st, p);
        break;
      }
      case 'discard': {
        removeFromHand(st, p, [a.card]);
        st.discard.push(a.card);
        log(st, `${P.name} discarded ${label(a.card)}.`);
        // with a house, groups still in hand are secret and do not need to be laid down
        if (hasHouse(st, p) && allGrouped(P.hand)) { endTongits(st, p); break; }
        P.blocked = false; P.turns = (P.turns ?? 9) + 1;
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

  // What the winner's special cards are worth: each loser pays `each`. Hidden four of a kinds and straight flushes,
  // aces in the hand, and aces that were added (sapaw) to the winner's melds, by anyone
  function secretBonus(st, p) {
    const hand = st.players[p].hand, A = amounts(st.rules);
    const groups = bestPartition(hand, true).melds.filter(m => bonusType(m)).map(m => ({ type: bonusType(m), cards: sortMeld(m), amount: A.special }));
    const aces = hand.filter(c => rank(c) === 1);
    const laid = st.melds.filter(m => m.owner === p).flatMap(m => m.aces || []);
    return { groups, aces, laid, ace: A.ace, acesAmount: aces.length * A.ace, laidAmount: laid.length * A.ace, each: groups.length * A.special + (aces.length + laid.length) * A.ace };
  }

  // whyFor(i): what loser i pays for: 'win', 'laban' or 'tongits'
  function settle(st, winner, kind, whyFor, extra) {
    const R = st.rules, A = amounts(R);
    const bonus = secretBonus(st, winner);
    const pays = {};
    let total = 0;
    st.players.forEach((P, i) => {
      if (i === winner) return;
      const burned = !hasHouse(st, i);
      const why = whyFor(i), normal = A[why], burnFee = burned ? A.burned : 0;
      const full = normal + burnFee + bonus.each, amt = R.noDebt ? Math.min(full, Math.max(0, P.chips)) : full;
      pays[i] = { amount: amt, short: full - amt, burned, why, normal, burnFee, bonus: bonus.each };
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
    settle(st, p, 'tongits', () => 'tongits');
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
    settle(st, winner, 'fight', i => (contenders.includes(i) ? 'laban' : 'win'), { caller: c, responses: Object.assign({}, f.responses) });
  }

  function endStockOut(st) {
    const order = [0, 1, 2].map(k => (st.lastStockDrawer + k) % 3);
    let contenders = order.filter(i => hasHouse(st, i));
    if (!contenders.length) contenders = order;
    const winner = lowest(st, contenders, order), dw = i => deadwoodValue(st.players[i].hand);
    const tie = contenders.filter(i => dw(i) === dw(winner)).length > 1; // then the last bunot wins, or else the next player after them
    log(st, `The stock ran out. Lowest hand: ${st.players[winner].name}.`);
    settle(st, winner, 'stock', () => 'win', { last: st.lastStockDrawer, tie });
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
      // Early in the round few points are rare, so it fights back with more: less than 35 after its first turn, then 30, 25 and 20 (the owner's numbers)
      const early = [34, 34, 29, 24, 19][P.turns] ?? 15;
      const at = Math.max(early, L.fightAt + (level === 'hard' ? Math.max(0, callerCards - 3) * 1.5 : 0));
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
        const own = t.find(i => st.melds[i].owner === p);
        if (rank(c) === 1) { // an ace pays the owner of the meld
          if (own === undefined && part.deadwood.length > 1) continue;
          return { type: 'layoff', card: c, meld: own ?? t[0] };
        }
        const other = t.find(i => st.melds[i].owner !== p); // laying on others also blocks their fight call
        return { type: 'layoff', card: c, meld: other ?? t[0] };
      }
    }
    const out = discardChoice(st, p, level, rnd);
    if (out === null) return { type: 'layoff', card: P.hand[0], meld: layoffTargets(st, P.hand[0])[0] };
    return { type: 'discard', card: out };
  }

  // ready-made chat messages. In public rooms the server accepts nothing else
  const CHAT = { emoji: ['😂', '👏', '🔥', '😭', '😎', '🎉'], quick: ['Ang galing!', 'Sayang!', 'Laban na!', 'Bilis naman!', 'Wait lang', 'Suwerte!', 'Isa pa!', 'Good game!'] };

  return {
    CHAT, SUITS, RANKS, DEFAULT_RULES, LEVELS, amounts, minCoins,
    suit, rank, value, isRed, label, longName,
    mulberry32, shuffle, newDeck,
    meldType, bonusType, secretBonus, isMeld, sortMeld, canLayOff, handValue, candidateMelds, bestPartition, isPuro, puroPairs, deadwoodValue,
    createMatch, startRound, check, apply, hasMeld, hasHouse, hasSpecial, top, layoffTargets, takeOptions, chooseAction
  };
})();
// Pusoy Dos rules engine + computer players. Pure logic, no DOM. Works in the browser and in Node.
// Rules agreed with the owner: see RULES-PUSOY-DOS.md. Cards have the same numbers as in engine.js.
const PusoyEngine = (() => {
  'use strict';
  const SUITS = ['♠', '♥', '♦', '♣'], RANKS = ['', 'A', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K'];
  const suit = c => Math.floor(c / 13), rank = c => (c % 13) + 1, label = c => RANKS[rank(c)] + SUITS[suit(c)];
  const SUIT_ORDER = [1, 2, 3, 0];                 // clubs lowest, then spades, hearts, diamonds highest
  const strength = c => SUIT_ORDER[suit(c)];
  const height = c => (rank(c) + 10) % 13;         // 3 is 0 ... ace is 11, 2 is 12
  const power = c => height(c) * 4 + strength(c);  // 3 of clubs is 0, 2 of diamonds is 51
  const byPower = (a, b) => power(a) - power(b);
  const points = c => Math.min(10, rank(c));       // butasan: ace 1, 2 to 10 their number, J Q K 10
  const butas = hand => hand.reduce((s, c) => s + points(c), 0);
  const TYPES = ['Straight', 'Flush', 'Full house', 'Four of a kind', 'Straight flush'];
  const NAMES = { 1: 'Aces', 6: '6s', 11: 'Jacks', 12: 'Queens', 13: 'Kings' };

  // What a set of cards is, or null. n: number of cards, t: kind of five-card hand, k: what decides between two of the same kind
  function combo(cards) {
    const n = cards.length; if (!n || n > 5 || n === 4) return null;
    const s = [...cards].sort(byPower), top = s[n - 1], many = NAMES[rank(top)] || rank(top) + 's';
    if (n < 4) {
      if (!s.every(c => rank(c) === rank(top))) return null;
      return n === 1 ? { n, t: 0, k: [power(top)], name: label(top) } : { n, t: 0, k: [height(top), strength(top)], name: (n === 2 ? 'Pair of ' : 'Three ') + many };
    }
    const by = new Map(); cards.forEach(c => by.set(rank(c), [...(by.get(rank(c)) || []), c]));
    const groups = [...by.values()].sort((a, b) => b.length - a.length), rs = [...by.keys()].sort((a, b) => a - b);
    const flush = cards.every(c => suit(c) === suit(top));
    let run = null; // an ace is low in A-2-3-4-5 and high in 10-J-Q-K-A. No other straight goes past the ace
    if (rs.length === 5) { if (rs[4] - rs[0] === 4) run = [rs[4], strength(by.get(rs[4])[0])]; else if (rs.join() === '1,10,11,12,13') run = [14, strength(by.get(1)[0])]; }
    const make = (t, k) => ({ n, t, k, name: TYPES[t] });
    if (run && flush) return make(4, run);
    if (groups[0].length === 4) return make(3, [height(groups[0][0])]);
    if (groups[0].length === 3 && groups.length === 2) return make(2, [height(groups[0][0])]);
    if (flush) return make(1, [strength(top), ...s.map(height).reverse()]); // the suit decides first
    return run ? make(0, run) : null;
  }
  function beats(a, b) {
    if (!a || !b || a.n !== b.n) return false;
    if (a.t !== b.t) return a.t > b.t;
    for (let i = 0; i < a.k.length; i++) if (a.k[i] !== b.k[i]) return a.k[i] > b.k[i];
    return false;
  }
  // Every combination in a hand
  function plays(hand) {
    const out = [], h = [...hand].sort(byPower), n = h.length, add = cards => { const x = combo(cards); if (x) out.push({ cards, combo: x }); };
    for (let a = 0; a < n; a++) {
      add([h[a]]);
      for (let b = a + 1; b < n; b++) {
        if (rank(h[a]) === rank(h[b])) { add([h[a], h[b]]); for (let c = b + 1; c < n; c++) if (rank(h[c]) === rank(h[a])) add([h[a], h[b], h[c]]); }
        for (let c = b + 1; c < n; c++) for (let d = c + 1; d < n; d++) for (let e = d + 1; e < n; e++) add([h[a], h[b], h[c], h[d], h[e]]);
      }
    }
    return out;
  }

  // ---------- a match ----------
  const PAY = { way: 'butasan', fixed: 50, point: 2 };
  const LIMITS = { fixed: [1, 5000, 1], point: [1, 100, 1] };
  function cleanPay(p = {}) {
    const f = k => { const [lo, hi, step] = LIMITS[k], v = Math.round(+p[k] / step) * step; return Number.isFinite(v) ? Math.min(hi, Math.max(lo, v)) : PAY[k]; };
    return { way: p.way === 'fixed' ? 'fixed' : 'butasan', fixed: f('fixed'), point: f('point') };
  }
  const startCoins = pay => Math.max(1000, pay.way === 'fixed' ? pay.fixed * 20 : pay.point * 400);
  const needCoins = pay => (pay.way === 'fixed' ? pay.fixed : pay.point * 40); // for one ordinary bad round
  // To sit down in a room: enough for two bad rounds. A bad round is a doubled fixed amount, or 100 points (50 points left, doubled)
  const badRound = pay => (pay.way === 'fixed' ? pay.fixed * 2 : pay.point * 100);
  const minCoins = pay => Math.ceil(badRound(pay) * 2 / 50) * 50;
  function createMatch({ names, coins, pay } = {}) {
    names = names || ['You', 'Cardo', 'Boyet', 'Birut']; pay = cleanPay(pay);
    return { game: 'pusoy', phase: 'over', round: 0, pay, result: null, log: [], players: names.map((name, i) => ({ name, chips: coins ? coins[i] : startCoins(pay), hand: [], pass: false, wins: 0 })) };
  }
  const say = (st, i, you, they, rest) => st.log.push(`${st.players[i].name} ${st.players[i].name === 'You' ? you : they}${rest}`);
  function startRound(st, rnd = Math.random) {
    const d = Array.from({ length: 52 }, (_, i) => i);
    for (let i = 51; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [d[i], d[j]] = [d[j], d[i]]; }
    st.players.forEach((P, i) => { P.hand = d.slice(i * 13, i * 13 + 13); P.pass = false; }); // with 3 players the other 13 cards are not used
    const low = st.players.flatMap(P => P.hand).sort(byPower)[0];
    Object.assign(st, { phase: 'play', round: st.round + 1, last: null, used: [], passes: 0, must: low, turn: st.players.findIndex(P => P.hand.includes(low)), result: null, moves: 0, log: [] });
    say(st, st.turn, 'have', 'has', ` the lowest card, ${label(low)}, and ${st.players[st.turn].name === 'You' ? 'start' : 'starts'}.`);
    return st;
  }
  // a: { type: 'play', cards } or { type: 'pass' }. Returns what is wrong, or ''
  function check(st, p, a) {
    if (st.phase !== 'play') return 'The round is over.';
    if (st.turn !== p) return 'It’s not your turn.';
    if (a && a.type === 'pass') return st.last ? '' : 'You start this pile, so you have to play.';
    if (!a || a.type !== 'play' || !Array.isArray(a.cards)) return 'That’s not possible.';
    const h = st.players[p].hand; if (new Set(a.cards).size !== a.cards.length || !a.cards.every(c => h.includes(c))) return 'You don’t have those cards.';
    const x = combo(a.cards); if (!x) return a.cards.length ? 'Those cards are not a combination.' : 'Choose cards first.';
    if (st.must !== null && !a.cards.includes(st.must)) return `The first play needs ${label(st.must)}.`;
    if (st.last && x.n !== st.last.combo.n) return `You need ${st.last.combo.n === 1 ? 'one card' : st.last.combo.n + ' cards'}.`;
    if (st.last && !beats(x, st.last.combo)) return `${x.name} is too low.`;
    return '';
  }
  // Plays or passes. When everyone else has passed, the pile is closed and its last player starts a new one
  function apply(st, p, a) {
    const err = check(st, p, a); if (err) throw new Error(err);
    const P = st.players[p], n = st.players.length; st.moves++;
    if (a.type === 'pass') {
      P.pass = true; st.passes++; say(st, p, 'pass', 'passes', '.');
      if (st.passes < n - 1) { st.turn = (p + 1) % n; return {}; }
      const by = st.last.by, closed = st.last; st.used.push(st.last.cards); st.last = null; st.passes = 0; st.turn = by; st.players.forEach(x => { x.pass = false; });
      say(st, by, 'start', 'starts', ' a new pile.'); return { closed };
    }
    const x = combo(a.cards), cards = [...a.cards].sort(byPower);
    if (st.last) st.used.push(st.last.cards);
    P.hand = P.hand.filter(c => !cards.includes(c)); st.players.forEach(q => { q.pass = false; }); // a pass only skips one turn
    st.last = { by: p, cards, combo: x }; st.passes = 0; st.must = null; say(st, p, 'play', 'plays', ` ${x.n === 5 ? 'a ' + x.name.toLowerCase() : x.name.replace(/^(Pair|Three)/, m => (m === 'Pair' ? 'a pair' : 'three'))}.`);
    if (P.hand.length) { st.turn = (p + 1) % n; return {}; }
    settle(st, p, x.n === 1 && rank(cards[0]) === 2); return { over: true };
  }
  function settle(st, w, double) {
    let total = 0;
    const pays = st.players.map((P, i) => { if (i === w) return null; const pts = butas(P.hand), amount = Math.min(P.chips, (st.pay.way === 'fixed' ? st.pay.fixed : pts * st.pay.point) * (double ? 2 : 1)); P.chips -= amount; total += amount; return { points: pts, amount }; });
    st.players[w].chips += total; st.players[w].wins++; st.phase = 'over'; st.result = { winner: w, double, pays, total };
    say(st, w, 'win', 'wins', ` ${total} coins.${double ? ' Pusoy Dos! Losers pay double.' : ''}`);
  }
  // Plays that are allowed now for player p
  const options = (st, p) => plays(st.players[p].hand).filter(o => !check(st, p, { type: 'play', cards: o.cards }));

  // For someone who runs out of time: pass, or the lowest card when they have to start
  const timeUp = (st, p) => (st.last ? { type: 'pass' } : { type: 'play', cards: [[...st.players[p].hand].sort(byPower)[0]] });

  // Auto sort: ways to split a hand into as few plays as possible, the best first. Every combination of up to two
  // five-card hands is tried; the rest goes into threes, pairs and loose cards. Returns [{ groups, loose }]
  function arrange(hand, max = 6) {
    const h = [...hand].sort(byPower), n = h.length, F = plays(h).filter(o => o.combo.n === 5).map(o => ({ m: o.cards.reduce((s, c) => s | 1 << h.indexOf(c), 0), o }));
    const cost = o => 3 - o.combo.t * 0.4 + o.cards.reduce((s, c) => s + (height(c) === 12 ? 6 : height(c) === 11 ? 1.5 : 0), 0); // keep the 2s free if possible
    F.forEach(f => { f.c = cost(f.o); }); const found = [], seen = new Set(), full = (1 << n) - 1;
    const rest = m => { const by = {}; for (let i = 0; i < n; i++) if (m >> i & 1) (by[height(h[i])] ??= []).push(h[i]); return Object.values(by); };
    const memo = new Map(), value = m => { // number of plays and loose low cards in what is left
      if (!memo.has(m)) { const cnt = Array(13).fill(0); for (let i = 0; i < n; i++) if (m >> i & 1) cnt[height(h[i])]++; let s = 0; for (let k = 0; k < 13; k++) if (cnt[k]) s += cnt[k] === 4 ? 200 : 100 + (cnt[k] === 1 ? (12 - k) * 0.5 : 0); memo.set(m, s); } return memo.get(m); };
    const add = fs => { const m = fs.reduce((s, f) => s & ~f.m, full); found.push({ fs, m, s: fs.length * 100 + fs.reduce((s, f) => s + f.c, 0) + value(m) }); };
    add([]); F.forEach((a, i) => { add([a]); for (let j = i + 1; j < F.length; j++) if (!(a.m & F[j].m)) add([a, F[j]]); });
    found.sort((a, b) => a.s - b.s); const out = [];
    for (const x of found) {
      if (out.length >= max || x.s > found[0].s + 130) break;
      const groups = x.fs.sort((a, b) => b.o.combo.t - a.o.combo.t).map(f => f.o.cards), loose = [];
      rest(x.m).sort((a, b) => b.length - a.length || height(b[0]) - height(a[0])).forEach(g => { if (g.length === 4) groups.push(g.slice(0, 2), g.slice(2)); else if (g.length > 1) groups.push(g); else loose.push(g[0]); });
      const key = groups.map(g => combo(g).t + ':' + g.map(height).sort().join()).sort().join('|'); if (seen.has(key)) continue; seen.add(key); // the same with other suits is not a new idea
      out.push({ groups, loose: loose.sort(byPower) });
    }
    return out;
  }

  // ---------- computer players: they only look at their own cards and at what everyone can see ----------
  const kinds = h => new Set(h.map(rank)).size;
  // about how many plays it takes to get rid of these cards. fives: the five-card hands in them
  function turnsLeft(h, fives) {
    let best = kinds(h); if (h.length < 5) return best;
    const has = new Set(h), F = fives.filter(f => f.every(c => has.has(c)));
    for (const f of F) { const r = h.filter(c => !f.includes(c)); let k = 1 + kinds(r); if (r.length >= 5) for (const g of F) if (g.every(c => r.includes(c))) { k = Math.min(k, 2 + kinds(r.filter(c => !g.includes(c)))); if (k <= 2) break; } if (k < best) best = k; if (best <= 1) break; }
    return best;
  }
  function chooseAction(st, p, level = 'normal', rnd = Math.random) {
    const hand = st.players[p].hand, L = options(st, p); if (!L.length) return { type: 'pass' };
    const play = o => ({ type: 'play', cards: o.cards }), out = L.find(o => o.cards.length === hand.length); if (out) return play(out);
    const least = Math.min(...st.players.filter((_, i) => i !== p).map(P => P.hand.length)), next = st.players[(p + 1) % st.players.length].hand.length;
    const high = o => o.cards.reduce((s, c) => s + height(c), 0) / o.cards.length, count = r => hand.filter(c => rank(c) === r).length;
    const broken = o => o.cards.filter(c => count(rank(c)) > o.cards.filter(d => rank(d) === rank(c)).length).length;
    const low = f => L.map(o => ({ o, s: f(o) })).sort((a, b) => a.s - b.s)[0];
    if (level === 'easy') { if (st.last && rnd() < 0.25) return { type: 'pass' }; return play(low(o => high(o) - (st.last ? 0 : o.cards.length * 0.4) + rnd() * 3).o); }
    if (level !== 'hard') {
      const rush = least <= 3 || hand.length <= 5;
      const b = low(o => high(o) + (rush ? 0 : o.cards.filter(c => height(c) >= 11).length * 6) + broken(o) * 1.5 - (st.last ? 0 : o.cards.length * 1.6)).o;
      return st.last && !rush && b.cards.length < 5 && b.cards.some(c => rank(c) === 2) ? { type: 'pass' } : play(b);
    }
    // hard: plan the whole hand, and keep the highest cards to get the lead back
    const fives = plays(hand).filter(o => o.combo.n === 5).map(o => o.cards), now = turnsLeft(hand, fives), rush = least <= 2, strong = o => o.cards.filter(c => height(c) >= 11).length;
    const cost = o => {
      const rest = turnsLeft(hand.filter(c => !o.cards.includes(c)), fives), n = o.cards.length;
      let s = rest * 10 + high(o) * (rush && st.last ? -0.6 : 0.55) + (rush || rest <= 2 ? 0 : strong(o) * 4 / n) - n * 0.6;
      if (n === 1 && next === 1) s += st.last ? -power(o.cards[0]) : 14 - power(o.cards[0]) * 0.8; // never help someone with one card left
      if (!st.last && n === 1 && least === 1) s += 8;
      return s;
    };
    const b = low(cost), rest = turnsLeft(hand.filter(c => !b.o.cards.includes(c)), fives);
    if (st.last && !rush && (rest >= now || strong(b.o) && b.o.cards.length < 5 && now > 3 && st.last.combo.k[0] < 36 && least > 5)) return { type: 'pass' };
    return play(b.o);
  }

  return { SUITS, RANKS, suit, rank, label, height, strength, power, byPower, points, butas, combo, beats, plays, PAY, LIMITS, cleanPay, startCoins, needCoins, minCoins, timeUp, createMatch, startRound, check, apply, options, arrange, chooseAction };
})();
// Pusoy (Chinese poker): 13 cards in three rows. Top 3, middle 5, back 5. The rules and the computer players.
// Not to be confused with Pusoy Dos (src/pusoy.js). In the code this game is called "rows"
const RowsEngine = (() => {
  const val = c => (c % 13 === 0 ? 14 : c % 13 + 1), suit = c => Math.floor(c / 13), T = ['High card', 'Pair', 'Two pair', 'Three of a kind', 'Straight', 'Flush', 'Full house', 'Four of a kind', 'Straight flush'], N = v => ({ 14: 'A', 13: 'K', 12: 'Q', 11: 'J' }[v] || '' + v);
  // Strength of 3 or 5 cards as one number. Suits never count. In a row of 3 there are no straights or flushes
  function rate(cards) {
    const m = {}; cards.forEach(c => { m[val(c)] = (m[val(c)] || 0) + 1; }); const v = Object.keys(m).map(Number).sort((a, b) => m[b] - m[a] || b - a), k = v.map(x => m[x]); let t = 0, w = v;
    if (cards.length === 5) { const fl = cards.every(c => suit(c) === suit(cards[0])); let st = v.length === 5 && v[0] - v[4] === 4; if (v.length === 5 && v[0] === 14 && v[1] === 5) { st = true; w = [5]; } t = st && fl ? 8 : k[0] === 4 ? 7 : k[0] === 3 && k[1] === 2 ? 6 : fl ? 5 : st ? 4 : k[0] === 3 ? 3 : k[0] === 2 && k[1] === 2 ? 2 : k[0] === 2 ? 1 : 0; }
    else t = k[0] === 3 ? 3 : k[0] === 2 ? 1 : 0;
    let s = t; for (let i = 0; i < 5; i++) s = s * 15 + (w[i] || 0); return { s, t, v: w, name: t === 0 ? `${N(w[0])} high` : t === 1 ? `Pair of ${N(w[0])}s` : t === 2 ? `Two pair, ${N(w[0])}s` : t === 3 ? `Three ${N(w[0])}s` : t === 7 ? `Four ${N(w[0])}s` : T[t] };
  }
  // Measured: 100 steps of how strong the rows of a good player are, over 12,000 hands. So chance() is how often a row beats one other player
  const SEEN = [[317700,422325,483075,533700,571050,581625,591525,625050,635175,639675,643275,645975,646875,682425,686250,690300,693675,696600,697500,699525,700200,700875,701100,726075,733500,739800,743175,744300,746550,747450,747900,749925,750825,751050,751500,751725,753075,754200,754425,754875,754875,755100,755100,755325,755325,755325,897750,938250,978750,1009125,1046250,1073250,1093500,1107000,1134000,1150875,1157625,1181250,1194750,1201500,1208250,1221750,1238625,1248750,1255500,1258875,1279125,1292625,1302750,1306125,1312875,1329750,1339875,1346625,1350000,1356750,1363500,1380375,1390500,1393875,1400625,1404000,1410750,1414125,1431000,1441125,1447875,1451250,1454625,1458000,1464750,1464750,1485000,1495125,1498500,1505250,1508625,1508625,1512000,2430000],[733772,892425,1033695,1095105,1146015,1195455,1236405,1253055,1286580,1297380,1311585,1344885,1350705,1357695,1384455,1395285,1401330,1402485,1406055,1438935,1449030,1449750,1452675,1459395,1460505,1466640,1467300,1499205,1500120,1502820,1503780,1506855,1510710,1513665,1514370,1514745,1678275,1730025,1780425,1786050,1830825,1837125,1841625,1885275,1891800,1895175,1934325,1941075,1947825,1981800,1987200,1997325,2002500,2035575,2043450,2053125,2083725,2090925,2103525,2133900,2143800,2157075,2185200,2205900,2413800,2458125,2505375,2555775,2606625,2664000,2720925,2802150,2866050,3001050,3290625,3290625,3359072,3359072,3413313,3413313,3467554,3467554,3521795,3521795,3576036,3630277,3630277,3684518,3738759,3738759,3793000,4277538,4378772,4389619,4440243,4483638,4494242,4530437,4548228,4782375],[1296930,1492455,1731825,1786050,1837125,1887300,1934325,1982025,1990125,2033100,2042325,2086200,2096775,2141775,2184750,2609325,3290625,3290625,3359072,3413313,3413313,3467554,3467554,3521795,3521795,3576036,3576036,3576036,3630277,3630277,3684518,3684518,3738759,3738759,3793000,3793000,3793000,4281167,4335379,4385747,4389588,4436163,4440003,4443152,4443873,4483653,4489922,4490883,4494197,4496672,4497619,4497893,4530437,4537427,4541043,4543922,4544822,4545109,4547987,4548452,4548711,4551137,4551633,4551893,4552277,4552372,4674375,4714875,4725000,4745250,4775625,4792500,4822875,4839750,4873500,4887000,4920750,4930875,4968000,4978125,4991625,5025375,5035500,5069250,5079375,5092875,5123250,5136750,5170500,5180625,5190750,5224500,5234625,5248125,5278500,5288625,5427000,5629500,5896125,6505054]];
  const chance = (r, x) => { const a = SEEN[r]; let lo = 0, hi = a.length; while (lo < hi) { const m = lo + hi >> 1; if (a[m] < x.s) lo = m + 1; else hi = m; } return lo / a.length; };
  function pickN(a, n) { const o = []; const go = (i, p) => { if (p.length === n) { o.push(p); return; } for (let j = i; j <= a.length - (n - p.length); j++) go(j + 1, [...p, a[j]]); }; go(0, []); return o; }
  // The best ways to set 13 cards, each a different kind of row. rivals: 1 in Bangkaan, everybody else in a normal game
  function ways(hand, rivals = 1, max = 4, split = null) {
    const at = new Map(hand.map((c, i) => [c, 1 << i])), bit = L => L.reduce((s, c) => s | at.get(c), 0), best = (r, x) => chance(r, x) ** rivals, full = (1 << 13) - 1, top = new Array(full + 1), all = [];
    const five = pickN(hand, 5).map(c => { const x = rate(c); return { c, b: bit(c), x, m: best(1, x), k: best(2, x) }; }); pickN(hand, 3).forEach(c => { const x = rate(c); top[bit(c)] = { c, x, f: best(0, x) }; });
    const worth = (a, b, c) => { if (split) return (split[0] * a + split[1] * b + split[2] * c) / 100 + 0.01 * (a + b + c); const p3 = a * b * c, p0 = (1 - a) * (1 - b) * (1 - c), p2 = a * b * (1 - c) + a * (1 - b) * c + (1 - a) * b * c, p1 = 1 - p3 - p2 - p0; return 2 * p3 + p2 + (rivals > 1 ? 0.4 * p1 : -p1 - 2 * p0) + 0.01 * (a + b + c); };
    for (const B of five) for (const M of five) { if (B.b & M.b || M.x.s > B.x.s) continue; const F = top[full ^ B.b ^ M.b]; if (F.x.s <= M.x.s) all.push({ F, M, B, e: worth(F.f, M.m, B.k) }); }
    all.sort((a, b) => b.e - a.e); const out = [], seen = new Set();
    for (const w of all) { const key = [w.F, w.M, w.B].map(z => z.x.t + ':' + (z.x.t ? z.x.v[0] : '')).join(); if (seen.has(key)) continue; seen.add(key); out.push({ rows: [w.F.c, w.M.c, w.B.c], e: w.e }); if (out.length === max) break; }
    return out;
  }
  // A computer player sets its cards. Easy often takes a worse way, Normal now and then
  function choose(hand, rivals = 1, level = 'normal', rnd = Math.random, split = null) { const L = ways(hand, rivals, level === 'easy' ? 8 : 3, split), x = rnd(); return L[level === 'hard' ? 0 : level === 'easy' ? Math.floor(x * L.length) : x < 0.8 ? 0 : Math.min(1, L.length - 1)].rows; }
  const ok = R => rate(R[2]).s >= rate(R[1]).s && rate(R[1]).s >= rate(R[0]).s;
  // Luck: wins at once. From high to low
  const LUCK = ['', '3 straights', 'No people', 'Six pairs', '3 colors', 'Four of a kind', 'Straight flush', 'Royal flush'];
  const straight = c => { const v = c.map(val).sort((x, y) => x - y), n = v.length; return new Set(v).size === n && (v[n - 1] - v[0] === n - 1 || v[n - 1] === 14 && v[n - 2] === n); }, flush = c => c.every(x => suit(x) === suit(c[0]));
  function three(hand, test) { for (const x of pickN(hand, 5)) { if (!test(x)) continue; const r = hand.filter(c => !x.includes(c)); for (const y of pickN(r, 5)) { if (!test(y)) continue; const z = r.filter(c => !y.includes(c)); if (test(z)) return rate(x).s >= rate(y).s ? [z, y, x] : [z, x, y]; } } return null; }
  function luck(hand) {
    const n = {}; hand.forEach(c => { n[val(c)] = (n[val(c)] || 0) + 1; }); const m = Object.values(n), out = (k, rows) => ({ k, name: LUCK[k], rows: rows || ways(hand)[0].rows });
    let sf = 0; [0, 1, 2, 3].forEach(u => { const v = hand.filter(c => suit(c) === u).map(val); if (v.includes(14)) v.push(1); for (let a = 1; a <= 10; a++) if ([0, 1, 2, 3, 4].every(i => v.includes(a + i))) sf = Math.max(sf, a); });
    if (sf) return out(sf === 10 ? 7 : 6); if (m.includes(4)) return out(5); let t = three(hand, flush); if (t) return out(4, t); if (m.reduce((a, x) => a + (x >> 1), 0) === 6) { const P = [], z = [...hand].sort((x, y) => val(y) - val(x)); while (z.length > 1) val(z[0]) === val(z[1]) ? P.push(z.splice(0, 2)) : z.push(z.shift()); return out(3, [[...P[4], z[0]], [...P[2], ...P[3], P[5][0]], [...P[0], ...P[1], P[5][1]]]); } if (!hand.some(c => [11, 12, 13].includes(val(c)))) return out(2); t = three(hand, straight); return t ? out(1, t) : null;
  }
  // bank: who is the bangka, or -1 when everybody plays against each other. mark: 1 is a point, -1 is not
  // have: everybody's coins, when nobody may go below zero. The bangka first gets what the losers pay, and then pays the winners, starting on his left
  // split: how much of the pot the best top, middle and back row win, in percent. A foul (rows in the wrong order) wins nothing
  const MIDDLE = [0, 100, 0], cleanSplit = p => (Array.isArray(p) && p.length === 3 && p.every(x => Number.isInteger(x) && x >= 0 && x <= 100) && p[0] + p[1] + p[2] === 100 ? [...p] : [...MIDDLE]);
  function parts(total, split) { const o = split.map(x => Math.floor(total * x / 100)); o[split.indexOf(Math.max(...split))] += total - o[0] - o[1] - o[2]; return o; }
  function settle(H, L, bank, bet, pot = 0, have = null, split = MIDDLE) {
    const n = H.length, X = H.map(R => R.map(rate)), mark = H.map(() => [0, 0, 0]), got = Array(n).fill(0), dbl = Array(n).fill(0), pay = (from, to, x) => { got[from] -= x; got[to] += x; }; const foul = H.map((R, i) => !L[i] && !ok(R)), part = H.map(() => [0, 0, 0]); let win = -1, take = 0;
    if (bank >= 0) H.forEach((_, i) => {
      if (i === bank) return; if (foul[i] && foul[bank]) { mark[i] = [-1, -1, -1]; return; } mark[i] = [0, 1, 2].map(r => (!foul[i] && (foul[bank] || X[i][r].s > X[bank][r].s) ? 1 : -1)); const p = mark[i].filter(x => x > 0).length;
      if (L[bank]) { dbl[i] = -1; return pay(i, bank, 2 * bet); } if (L[i]) { dbl[i] = 1; return pay(bank, i, 2 * bet); }
      if (foul[i] !== foul[bank]) { dbl[i] = 0; return foul[i] ? pay(i, bank, bet) : pay(bank, i, bet); } // a foul costs the bet, never double (owner)
      if (p > 1) { dbl[i] = p === 3 ? 1 : 0; pay(bank, i, bet * (p === 3 ? 2 : 1)); } else { dbl[i] = p ? 0 : -1; pay(i, bank, bet * (p ? 1 : 2)); }
    });
    else {
      const K = L.map(l => (l ? l.k : 0)), best = Math.max(...K), share = (sum, w, r) => w.forEach((i, k) => { const x = Math.floor(sum / w.length) + (k < sum % w.length ? 1 : 0); got[i] += x; part[i][r] = x; mark[i][r] = 1; }); mark.forEach(m => m.fill(-1));
      if (best) { const w = K.map((k, i) => i).filter(i => K[i] === best); H.forEach((_, i) => { got[i] = -2 * bet; dbl[i] = w.includes(i) ? 1 : 0; }); share(2 * bet * n + pot, w, 1); mark.forEach(m => m.fill(-1)); }
      else if (foul.every(Boolean)) return { X, mark, foul, part, pts: Array(n).fill(0), got, dbl, win, pot, take }; // everybody gets the bet back
      else { got.fill(-bet); const P = parts(bet * n + pot, split); [0, 1, 2].forEach(r => { if (!P[r]) return; const v = X.map((x, i) => (foul[i] ? -1 : x[r].s)), top = Math.max(...v); share(P[r], v.map((x, i) => i).filter(i => v[i] === top), r); }); }
      win = got.indexOf(Math.max(...got)); take = pot; pot = 0;
    }
    if (have && bank >= 0) {
      got.forEach((g, i) => { if (i !== bank && g < 0) got[i] = -Math.min(-g, have[i]); }); let left = have[bank] - got.reduce((s, g, i) => s + (i !== bank && g < 0 ? g : 0), 0);
      for (let k = 1; k < n; k++) { const i = (bank + k) % n; if (got[i] > 0) { got[i] = Math.min(got[i], left); left -= got[i]; } } got[bank] = left - have[bank];
    }
    return { X, mark, foul, part, pts: mark.map(m => m.filter(x => x > 0).length), got, dbl, win, pot, take };
  }
  const LIMITS = [10, 5000], cleanBet = b => Math.min(LIMITS[1], Math.max(LIMITS[0], Math.round(+b) || 50));
  // Enough for the worst round: 2 times the bet, and for the bangka that from everybody
  const need = (bet, bangka, n) => bet * 2 * (bangka ? n - 1 : 1);
  function deal(n, rnd = Math.random) { const d = [...Array(52).keys()]; for (let i = 51; i; i--) { const j = Math.floor(rnd() * (i + 1)); [d[i], d[j]] = [d[j], d[i]]; } return Array.from({ length: n }, (_, i) => d.slice(i * 13, i * 13 + 13)); }

  // ---------- a match in an online room. Everybody sets the cards at the same time ----------
  const cleanRules = (m = {}) => ({ mode: m.mode === 'bang' ? 'bang' : 'all', n: [2, 3].includes(+m.n) ? +m.n : 4, bet: cleanBet(m.bet), split: cleanSplit(m.split), luck: m.luck === true }); // split and luck are for a normal game. In Bangkaan luck is always on
  // The most one round can cost: 2 times the bet, or only the bet in a normal game without luck. To sit down: enough to be the bangka once, or for two such rounds
  const needCoins = r => r.bet * (r.mode === 'bang' || r.luck ? 2 : 1), minCoins = r => (r.mode === 'bang' ? need(r.bet, true, r.n) : needCoins(r) * 2), startCoins = r => Math.max(1000, r.bet * 20);
  const createMatch = ({ names, rules, bank = 0 }) => ({ game: 'rows', phase: 'over', round: 0, moves: 0, mode: rules.mode, bet: rules.bet, split: cleanSplit(rules.split), luck: !!rules.luck, bank, pot: 0, result: null, log: [], players: names.map(name => ({ name, chips: 0, wins: 0, hand: [], rows: null, ready: false, luck: null })) });
  const noteOf = (st, t) => { st.log.push(t); if (st.log.length > 60) st.log.shift(); };
  function startRound(st, rnd = Math.random) {
    const P = st.players, n = P.length, H = deal(n, rnd); Object.assign(st, { phase: 'play', round: st.round + 1, moves: 0, result: null }); P.forEach((p, i) => Object.assign(p, { hand: H[i], rows: null, ready: false, luck: null, lucky: (st.mode === 'bang' || !!st.luck) && !!luck(H[i]) })); // lucky: a secret until it shows itself
    if (st.mode === 'bang') { // the next player who can pay everybody double. Nobody can: whoever has the most
      const from = st.round === 1 ? st.bank : st.bank + 1, order = P.map((_, k) => (from + k) % n); st.bank = order.find(i => P[i].chips >= need(st.bet, true, n)) ?? order.reduce((a, i) => (P[i].chips > P[a].chips ? i : a)); noteOf(st, `Round ${st.round}: ${P[st.bank].name} is the bangka`);
    } else noteOf(st, `Round ${st.round}`);
  }
  const actors = st => (st.phase === 'play' ? st.players.map((_, i) => i).filter(i => !st.players[i].ready) : []), forced = (st, i) => !!st.players[i].lucky;
  function check(st, i, a) {
    const p = st.players[i]; if (st.phase !== 'play') return 'The round is over.'; if (!p || p.ready) return 'Your cards are set already.'; if (a.type === 'luck') return forced(st, i) ? '' : 'You have no luck.';
    if (a.type !== 'set' || !Array.isArray(a.rows) || a.rows.map(r => r.length).join() !== '3,5,5') return 'Make three rows first.'; const c = a.rows.flat(); if (new Set(c).size !== 13 || c.some(x => !p.hand.includes(x))) return 'Those are not your cards.';
    if (forced(st, i)) return 'You have luck!'; return ''; // the wrong order is allowed: that is a foul
  }
  function apply(st, i, a) { // the last one who is ready, or luck that ends the round, opens all the cards
    const P = st.players, p = P[i], bank = st.mode === 'bang' ? st.bank : -1; st.moves++; p.ready = true;
    if (a.type === 'luck') { const l = luck(p.hand); p.luck = { k: l.k, name: l.name }; p.rows = l.rows; noteOf(st, `LUCK! ${p.name}: ${l.name}`); } else p.rows = a.rows.map(r => r.slice());
    const now = a.type === 'luck' && (bank < 0 || i === bank); if (!now && P.some(q => !q.ready)) return {};
    P.forEach(q => { if (q.ready) return; const l = q.lucky && luck(q.hand); if (l) { q.luck = { k: l.k, name: l.name }; q.rows = l.rows; } else q.rows = choose(q.hand, bank < 0 ? P.length - 1 : 1, 'hard', Math.random, bank < 0 ? cleanSplit(st.split) : null); });
    const L = P.map(q => q.luck), { X, ...r } = settle(P.map(q => q.rows), L, bank, st.bet, st.pot, P.map(q => q.chips), cleanSplit(st.split)); if (bank < 0) st.pot = r.pot;
    r.got.forEach((g, k) => { P[k].chips += g; if (g > 0) P[k].wins++; }); st.result = { ...r, fast: bank < 0 ? L.some(Boolean) : !!L[bank] }; st.phase = 'over';
    noteOf(st, bank < 0 ? (r.win < 0 ? 'Everybody foul: the bets go back' : P.map((q, k) => (r.got[k] > 0 ? `${q.name} +${r.got[k]}` : '')).filter(Boolean).join(', ')) : P.map((q, k) => (r.got[k] ? `${q.name} ${r.got[k] > 0 ? '+' : '−'}${Math.abs(r.got[k])}` : '')).filter(Boolean).join(', ')); return { over: true };
  }
  function chooseAction(st, i, level = 'normal', rnd = Math.random) { const p = st.players[i]; return p.lucky ? { type: 'luck' } : { type: 'set', rows: choose(p.hand, st.mode === 'bang' ? 1 : st.players.length - 1, level, rnd, st.mode === 'bang' ? null : cleanSplit(st.split)) }; }
  const timeUp = (st, i) => chooseAction(st, i, 'hard'); // the time is up: the game sets the cards as well as it can
  return { cleanRules, minCoins, needCoins, startCoins, createMatch, startRound, actors, forced, check, apply, chooseAction, timeUp, val, suit, rate, chance, ways, choose, ok, luck, settle, parts, cleanSplit, MIDDLE, pickN, LUCK, LIMITS, cleanBet, need, deal };
})();
// Color Game from the perya: chips on six colors, three dice. The rules and the computer players. Pure logic, no DOM.
// The bangka pays the winners and keeps the lost chips. bank: who that is, or -1 for Mang Jun (only against the computer, he always has enough)
const ColorEngine = (() => {
  const COLORS = ['Red', 'Blue', 'Green', 'Yellow', 'Pink', 'White'], LIMITS = [10, 5000], sum = a => a.reduce((x, y) => x + y, 0);
  // max: the most one player can put down in a round. The four chips are made from it: 10, 20, 50 and 100 with the Normal amount
  const cleanMax = m => Math.min(LIMITS[1], Math.max(LIMITS[0], Math.round((+m || 100) / 10) * 10)), unit = max => max / 10, chips = max => [1, 2, 5, 10].map(x => x * unit(max));
  const cleanRules = (m = {}) => ({ n: [2, 3, 5, 6].includes(+m.n) ? +m.n : 4, max: cleanMax(m.max) });
  const minCoins = r => r.max * 2, needCoins = r => unit(r.max), startCoins = r => Math.max(1000, r.max * 20);
  // The worst round for the bangka: everybody has everything on one color, and it comes up three times.
  // So the highest bet of a round goes down with the bangka's coins, and the bangka can always pay. Below half the amount someone else is the bangka
  const need = (max, n) => Math.ceil(3 * (n - 1) * max / 2), limit = (max, coins, n) => Math.min(max, Math.max(unit(max), Math.floor(coins / (3 * (n - 1)) / unit(max)) * unit(max)));
  const count = res => COLORS.map((_, c) => res.filter(x => x === c).length), roll = (rnd = Math.random) => [0, 0, 0].map(() => Math.min(5, Math.floor(rnd() * 6)));
  // Your color once, twice or three times: 1, 2 or 3 times those chips. Not at all: they are gone
  const win = (bets, m) => bets.reduce((a, x, c) => a + (m[c] ? x * m[c] : -x), 0);
  // have: everybody's coins, so nobody goes below zero. The bangka first gets what the losers pay, and then pays the winners, starting on his left
  function settle(B, bank, res, have) {
    const n = B.length, m = count(res), got = B.map((b, i) => (i === bank ? 0 : Math.max(win(b, m), have ? -have[i] : -Infinity))); if (bank < 0) return { m, got, jun: -sum(got) };
    let left = (have ? have[bank] : Infinity) - sum(got.filter(g => g < 0)); for (let k = 1; k < n; k++) { const i = (bank + k) % n; if (got[i] > 0) { got[i] = Math.min(got[i], left); left -= got[i]; } }
    got[bank] = -sum(got) || 0; return { m, got, jun: 0 };
  }

  // ---------- a match: everybody puts chips down at the same time, then the bangka rolls ----------
  const createMatch = ({ names, rules, bank = 0 }) => ({ game: 'color', phase: 'over', round: 0, moves: 0, max: rules.max, limit: rules.max, bank, result: null, log: [], players: names.map(name => ({ name, chips: 0, wins: 0, bets: COLORS.map(() => 0), ready: false })) });
  const noteOf = (st, t) => { st.log.push(t); if (st.log.length > 60) st.log.shift(); }, turnTo = (st, now) => { // the next player who can be the bangka. Nobody can: whoever has the most
    const P = st.players, n = P.length, order = P.map((_, k) => (now + k) % n); return order.find(i => P[i].chips >= need(st.max, n)) ?? order.reduce((a, i) => (P[i].chips > P[a].chips ? i : a)); };
  function startRound(st) {
    Object.assign(st, { phase: 'bet', round: st.round + 1, moves: 0, result: null }); st.players.forEach(p => Object.assign(p, { bets: COLORS.map(() => 0), ready: false }));
    if (st.bank >= 0) { st.bank = turnTo(st, st.round === 1 ? st.bank : st.bank + 1); st.limit = limit(st.max, st.players[st.bank].chips, st.players.length); st.players[st.bank].ready = true; noteOf(st, `Round ${st.round}: ${st.players[st.bank].name} is the bangka`); }
    else { st.limit = st.max; noteOf(st, `Round ${st.round}`); }
  }
  const actors = st => (st.phase === 'bet' ? st.players.map((_, i) => i).filter(i => !st.players[i].ready) : st.phase === 'roll' && st.bank >= 0 ? [st.bank] : []);
  function check(st, i, a) {
    if (a.type === 'roll') return st.phase === 'bet' ? 'Wait until everybody is ready.' : st.phase !== 'roll' ? 'The round is over.' : i !== st.bank ? 'Only the bangka rolls the dice.' : '';
    const p = st.players[i]; if (a.type !== 'bet' || !Array.isArray(a.bets) || a.bets.length !== 6 || !a.bets.every(x => Number.isInteger(x) && x >= 0)) return 'That move is not possible.';
    if (st.phase !== 'bet') return 'Too late: the bets are closed.'; if (i === st.bank) return 'You’re the bangka this round.'; if (p.ready) return 'Your chips are down already.';
    const t = sum(a.bets); return t > st.limit ? `The highest bet this round is ${st.limit}.` : t > p.chips ? 'You don’t have that many coins.' : '';
  }
  function apply(st, i, a, rnd = Math.random) {
    const P = st.players; st.moves++;
    if (a.type === 'bet') { P[i].bets = a.bets.slice(); P[i].ready = true; if (P.every(p => p.ready)) st.phase = 'roll'; return {}; }
    const res = roll(rnd), r = settle(P.map(p => p.bets), st.bank, res, P.map(p => p.chips)); r.got.forEach((g, k) => { P[k].chips += g; if (g > 0) P[k].wins++; }); st.result = { res, ...r }; st.phase = 'over';
    noteOf(st, res.map(c => COLORS[c]).join(', ')); noteOf(st, P.map((p, k) => (r.got[k] ? `${p.name} ${r.got[k] > 0 ? '+' : '−'}${Math.abs(r.got[k])}` : '')).filter(Boolean).join(', ') || 'Nobody wins or loses'); return { over: true };
  }
  // A computer player: one or two colors, a chip on each
  function chooseAction(st, i, level, rnd = Math.random) {
    if (st.phase === 'roll') return { type: 'roll' }; const bets = COLORS.map(() => 0); let left = Math.min(st.limit, st.players[i].chips);
    for (let k = rnd() < 0.45 ? 2 : 1; k; k--) { const L = chips(st.max).slice(0, 3).filter(x => x <= left); if (!L.length) break; const x = L[Math.floor(rnd() * L.length)]; bets[Math.floor(rnd() * 6)] += x; left -= x; } return { type: 'bet', bets };
  }
  const timeUp = st => (st.phase === 'roll' ? { type: 'roll' } : { type: 'bet', bets: COLORS.map(() => 0) }); // the time is up, or someone is away: no chips, that costs nothing
  return { COLORS, LIMITS, cleanMax, cleanRules, unit, chips, minCoins, needCoins, startCoins, need, limit, count, roll, win, settle, createMatch, startRound, turnTo, actors, check, apply, chooseAction, timeUp, sum };
})();
// Bingo from the fiesta: 75 numbers, 1 to 4 cards each, one pot. The rules and the computer players. Pure logic: no screen and no clock.
// A round: everybody buys cards (buy), the numbers are called one by one (call), someone has bingo and the others get a last chance (last), the pot is paid (over).
const BingoEngine = (() => {
  const LET = 'BINGO', FREE = 12, LIMITS = [5, 500], SIZES = [2, 5, 10, 15, 20], MAXCARDS = 4, R = [0, 1, 2, 3, 4], sum = a => a.reduce((x, y) => x + y, 0);
  const LINES = [...R.map(r => R.map(c => r * 5 + c)), ...R.map(c => R.map(r => r * 5 + c)), R.map(i => i * 6), R.map(i => 4 + i * 4)], X = [...new Set([...LINES[10], ...LINES[11]])], ALL = [...Array(25).keys()];
  // Patterns: the cells that have to be full, 0 to 24 from left to right. One of the lists is enough
  const PATS = { line: { name: 'Any line', sub: 'Across, down or slanted', sets: LINES }, corners: { name: 'Four corners', sub: 'Only the corners count', sets: [[0, 4, 20, 24]] }, x: { name: 'Big X', sub: 'Both slanted lines', sets: [X] }, full: { name: 'Blackout', sub: 'The whole card', sets: [ALL] } };
  const ORDER = ['line', 'corners', 'x', 'line', 'corners', 'full']; // mix: another pattern every round. Blackout takes over four minutes, so only one in six
  const cleanPrice = p => Math.min(LIMITS[1], Math.max(LIMITS[0], Math.round((+p || 20) / 5) * 5));
  const cleanRules = (m = {}) => ({ n: SIZES.includes(+m.n) ? +m.n : 10, price: cleanPrice(m.price), pat: PATS[m.pat] && Object.prototype.hasOwnProperty.call(PATS, m.pat) ? m.pat : 'mix' });
  const minCoins = r => r.price * MAXCARDS, needCoins = r => r.price, startCoins = r => Math.max(1000, r.price * 50), fine = price => Math.max(1, Math.round(price / 2));
  const col = n => Math.floor((n - 1) / 15), mix = (a, rnd) => { for (let i = a.length - 1; i > 0; i--) { const j = Math.min(i, Math.floor(rnd() * (i + 1))); [a[i], a[j]] = [a[j], a[i]]; } return a; };
  // B has five numbers of 1 to 15, I of 16 to 30, and so on. 0 is the free one in the middle
  const newCard = rnd => { const C = R.map(c => mix(Array.from({ length: 15 }, (_, i) => c * 15 + i + 1), rnd).slice(0, 5)); return ALL.map(i => (i === FREE ? 0 : C[i % 5][Math.floor(i / 5)])); };
  const missing = (card, pat, has) => Math.min(...PATS[pat].sets.map(L => L.filter(i => i !== FREE && !has(card[i], i)).length)); // how many numbers to go
  const lineOf = (card, pat, out) => PATS[pat].sets.find(L => L.every(i => i === FREE || out.includes(card[i])));
  const toGo = (st, i) => { const S = new Set(st.out), C = st.players[i].cards; return C.length ? Math.min(...C.map(c => missing(c, st.pat, n => S.has(n)))) : null; }, hasBingo = (st, i) => toGo(st, i) === 0;

  const createMatch = ({ names, rules }) => ({ game: 'bingo', phase: 'over', round: 0, moves: 0, price: rules.price, rule: rules.pat, pat: 'line', kitty: 0, out: [], balls: [], claims: [], result: null, log: [], players: names.map(name => ({ name, chips: 0, wins: 0, cards: [], paid: 0, ready: false, to: null })) });
  const noteOf = (st, t) => { st.log.push(t); if (st.log.length > 60) st.log.shift(); };
  function startRound(st, rnd = Math.random) {
    const round = st.round + 1; Object.assign(st, { phase: 'buy', round, moves: 0, kitty: 0, pat: st.rule === 'mix' ? ORDER[(round - 1) % ORDER.length] : st.rule, out: [], claims: [], result: null, balls: mix(Array.from({ length: 75 }, (_, i) => i + 1), rnd) });
    st.players.forEach(p => Object.assign(p, { cards: [], paid: 0, ready: false, to: null })); noteOf(st, `Round ${round}: ${PATS[st.pat].name}`);
  }
  const actors = st => (st.phase === 'buy' ? st.players.map((_, i) => i).filter(i => !st.players[i].ready) : []);
  function check(st, i, a) {
    const p = st.players[i]; if (a.type === 'buy') { if (st.phase !== 'buy') return 'Too late: the numbers are being called.'; if (p.ready) return 'You have your cards already.'; if (!Number.isInteger(a.n) || a.n < 0 || a.n > MAXCARDS) return 'That move is not possible.'; return a.n * st.price > p.chips ? 'You don’t have that many coins.' : ''; }
    if (a.type !== 'bingo') return 'That move is not possible.'; if (st.phase !== 'call' && st.phase !== 'last') return st.phase === 'buy' ? 'The numbers aren’t called yet.' : 'The round is over.'; if (!p.cards.length) return 'You have no card this round.'; if (st.claims.includes(i)) return 'You have bingo already!';
    return hasBingo(st, i) || p.chips >= fine(st.price) ? '' : 'Not a bingo yet.';
  }
  // Returns { foul: true } for a wrong bingo: half a card goes into the pot
  function apply(st, i, a, rnd = Math.random) {
    const p = st.players[i]; st.moves++;
    if (a.type === 'buy') { p.ready = true; p.paid = a.n * st.price; p.chips -= p.paid; st.kitty += p.paid; p.cards = Array.from({ length: a.n }, () => newCard(rnd)); if (st.players.every(q => q.ready)) { st.phase = 'call'; st.players.forEach((q, k) => { q.to = toGo(st, k); }); noteOf(st, `The pot is ${st.kitty}`); } return {}; }
    if (hasBingo(st, i)) { st.claims.push(i); st.phase = 'last'; noteOf(st, `${p.name}: bingo!`); return { bingo: true }; }
    const f = fine(st.price); p.chips -= f; p.paid += f; st.kitty += f; noteOf(st, `${p.name}: not a bingo yet, ${f} coins go into the pot`); return { foul: true };
  }
  // The next number. Null when all 75 are out
  function draw(st) { const n = st.balls[st.out.length]; if (n === undefined) return null; st.out.push(n); st.moves++; st.players.forEach((p, i) => { p.to = toGo(st, i); }); return n; }
  const buyers = st => st.players.map((_, i) => i).filter(i => st.players[i].cards.length);
  function finish(st) { // everybody with bingo shares the pot. What can't be shared goes to who was first
    const W = st.claims, got = st.players.map(p => -p.paid), share = Math.floor(st.kitty / W.length); W.forEach((i, k) => { const x = share + (k ? 0 : st.kitty - share * W.length); st.players[i].chips += x; st.players[i].wins++; got[i] += x; });
    st.result = { pot: st.kitty, share, got, count: st.out.length, wins: W.map(i => { const card = st.players[i].cards.find(c => lineOf(c, st.pat, st.out)); return { i, card, line: lineOf(card, st.pat, st.out) }; }) }; st.phase = 'over'; noteOf(st, `${W.map(i => st.players[i].name).join(' and ')} +${share}`);
  }
  function cancel(st) { st.players.forEach(p => { p.chips += p.paid; p.paid = 0; }); st.kitty = 0; st.result = { none: true, pot: 0, share: 0, got: st.players.map(() => 0), count: 0, wins: [] }; st.phase = 'over'; noteOf(st, 'Nobody plays, everybody gets the coins back'); } // too few people bought a card
  function chooseAction(st, i, level, rnd = Math.random) { if (st.phase !== 'buy') return { type: 'bingo' }; const x = rnd(), n = x < 0.45 ? 1 : x < 0.8 ? 2 : 3; return { type: 'buy', n: Math.min(n, Math.floor(st.players[i].chips / st.price)) }; }
  const timeUp = () => ({ type: 'buy', n: 0 }); // too late, or away: no card, that costs nothing
  return { LET, FREE, LIMITS, SIZES, MAXCARDS, PATS, ORDER, cleanPrice, cleanRules, minCoins, needCoins, startCoins, fine, col, newCard, missing, lineOf, toGo, hasBingo, createMatch, startRound, actors, check, apply, draw, buyers, finish, cancel, chooseAction, timeUp, sum };
})();
// Unggoy-ungguyan: one card has no partner, and nobody wants to end with it. The rules and the computer players. Pure logic, no DOM.
// Cards are 0..51: rank = c % 13. The order of a hand is only known to its owner, so a place in it (0, 1, 2 …) tells nothing.
const UnggoyEngine = (() => {
  const LIMITS = [5, 1000], rank = c => c % 13, sum = a => a.reduce((x, y) => x + y, 0);
  const cleanEach = m => Math.min(LIMITS[1], Math.max(LIMITS[0], Math.round((+m || 20) / 5) * 5)); // what the unggoy pays to each of the others
  const cleanRules = (m = {}) => ({ n: [3, 5, 6].includes(+m.n) ? +m.n : 4, each: cleanEach(m.each) });
  const needCoins = r => r.each * (r.n - 1), minCoins = r => needCoins(r) * 2, startCoins = r => Math.max(1000, needCoins(r) * 10); // one lost round, and enough for two
  const mix = (a, rnd) => { for (let i = a.length - 1; i > 0; i--) { const j = Math.min(i, Math.floor(rnd() * (i + 1))); [a[i], a[j]] = [a[j], a[i]]; } return a; };
  function pairs(hand) { const w = new Map(), out = []; hand.forEach(c => { const r = rank(c); if (w.has(r)) { out.push([w.get(r), c]); w.delete(r); } else w.set(r, c); }); return out; }
  const label = c => ['A', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K'][rank(c)] + '♠♥♦♣'[Math.floor(c / 13)];

  // ---------- a match ----------
  // turn: who takes a card. The others with cards are still in; whoever has none left is safe. ape: the unggoy of the last round, who starts the next one
  const createMatch = ({ names, rules, first = 0 }) => ({ game: 'unggoy', phase: 'over', round: 0, moves: 0, each: rules.each, turn: first, ape: -1, hid: null, pile: [], last: null, result: null, log: [], players: names.map(name => ({ name, chips: 0, wins: 0, hand: [], first: [], up: -1, place: 0 })) });
  const note = (st, t) => { st.log.push(t); if (st.log.length > 60) st.log.shift(); }, inn = st => st.players.map((_, i) => i).filter(i => st.players[i].hand.length);
  const after = (st, i) => { const n = st.players.length; for (let k = 1; k <= n; k++) if (st.players[(i + k) % n].hand.length && (i + k) % n !== i) return (i + k) % n; return -1; }; // the next one with cards
  const target = st => (st.phase === 'play' ? after(st, st.turn) : -1); // whose hand the card comes from
  const safe = (st, i) => { const p = st.players[i]; if (!p.hand.length && !p.place) { p.place = 1 + Math.max(...st.players.map(x => x.place)); note(st, `${p.name} ${p.name === 'You' ? 'are' : 'is'} safe`); } };
  function startRound(st, rnd = Math.random) {
    const P = st.players, n = P.length;
    do { // one card is put away, and all the others are dealt. The pairs go at once: a phone shows its own first hand until its player throws them
      const D = mix(Array.from({ length: 52 }, (_, i) => i), rnd); st.hid = D.pop(); st.pile = []; P.forEach(p => Object.assign(p, { hand: [], up: -1, place: 0 })); D.forEach((c, i) => P[(st.round + i) % n].hand.push(c));
      P.forEach((p, i) => { p.first = p.hand.slice(); const x = pairs(p.hand), gone = x.flat(); p.hand = mix(p.hand.filter(c => !gone.includes(c)), rnd); x.forEach(c => st.pile.push({ by: i, cards: c })); });
    } while (inn(st).length < 2);
    Object.assign(st, { phase: 'play', round: st.round + 1, moves: 0, last: null, result: null }); note(st, `Round ${st.round}`); P.forEach((_, i) => safe(st, i));
    if (st.ape >= 0) st.turn = st.ape; if (!P[st.turn].hand.length) st.turn = after(st, st.turn);
  }
  function check(st, i, a) {
    const p = st.players[i]; if (st.phase !== 'play') return 'The round is over.'; if (a.type === 'mix') return p.hand.length ? '' : 'You have no cards left.';
    if (a.type === 'up') return Number.isInteger(a.at) && a.at >= -1 && a.at < p.hand.length ? '' : 'That move is not possible.';
    if (a.type !== 'take') return 'That move is not possible.'; if (i !== st.turn) return 'It’s not your turn.';
    return Number.isInteger(a.at) && a.at >= 0 && a.at < st.players[target(st)].hand.length ? '' : 'That card is not there any more.';
  }
  function apply(st, i, a, rnd = Math.random) {
    const P = st.players, p = P[i]; if (a.type === 'mix') { mix(p.hand, rnd); p.up = -1; return {}; } if (a.type === 'up') { p.up = a.at === p.up ? -1 : a.at; return {}; } // a card pushed up: a trap, or not?
    const from = target(st), q = P[from], [card] = q.hand.splice(a.at, 1), two = p.hand.find(c => rank(c) === rank(card)), pair = two === undefined ? null : [two, card]; q.up = -1; st.moves++; p.first = [];
    if (pair) { p.hand.splice(p.hand.indexOf(two), 1); if (p.up >= p.hand.length) p.up = -1; st.pile.push({ by: i, cards: pair }); } else { p.hand.splice(Math.floor(rnd() * (p.hand.length + 1)), 0, card); p.up = -1; }
    st.last = { by: i, from, at: a.at, card, pair }; note(st, `${p.name} took a card from ${q.name}${pair ? ` and threw ${pair.map(label).join(' ')}` : ''}`); safe(st, from); safe(st, i);
    const L = inn(st); if (L.length > 1) { st.turn = after(st, i); return {}; } finish(st, L[0]); return { over: true };
  }
  function finish(st, ape) { // the last card: its owner pays everybody the same. Never more than there is
    const P = st.players, each = Math.min(st.each, Math.floor(P[ape].chips / (P.length - 1))), got = P.map((_, i) => (i === ape ? -each * (P.length - 1) || 0 : each));
    got.forEach((g, i) => { P[i].chips += g; if (i !== ape) P[i].wins++; }); Object.assign(st, { phase: 'over', ape, result: { ape, card: P[ape].hand[0], hid: st.hid, each, got } }); note(st, `${P[ape].name} ${P[ape].name === 'You' ? 'are' : 'is'} the unggoy`);
  }
  // A computer player can't see the cards. A card that is pushed up is tempting, so it takes that one about half of the time
  function chooseAction(st, i, level, rnd = Math.random) { const q = st.players[target(st)], n = q.hand.length; return { type: 'take', at: q.up >= 0 && rnd() < 0.45 ? q.up : Math.min(n - 1, Math.floor(rnd() * n)) }; }
  const timeUp = st => ({ type: 'take', at: (st.moves * 7 + st.round) % st.players[target(st)].hand.length }); // the time is up: some card
  return { LIMITS, rank, label, pairs, cleanEach, cleanRules, minCoins, needCoins, startCoins, createMatch, startRound, inn, after, target, check, apply, chooseAction, timeUp, sum };
})();
// Lucky 9: two cards, one more if you dare, closest to 9 wins. The rules and the computer players. Pure logic, no DOM.
// Only ace to 9 of a normal deck. A card is 0..51 as everywhere (c % 13 is 0 for the ace), and only the last digit of the sum counts.
// mode all ("Normal"): everybody puts the bet in one pot. mode bang ("Bangkaan"): everybody plays against the bangka, who decides last
const LuckyEngine = (() => {
  const LIMITS = [10, 5000], val = c => c % 13 + 1, sum = a => a.reduce((x, y) => x + y, 0), points = h => sum(h.map(val)) % 10;
  const nine = h => h.length === 2 && points(h) === 9, score = h => (nine(h) ? 10 : points(h)); // a Lucky 9 beats a 9 with three cards
  const label = c => ['A', '2', '3', '4', '5', '6', '7', '8', '9'][c % 13] + '♠♥♦♣'[Math.floor(c / 13)];
  const cleanBet = b => Math.min(LIMITS[1], Math.max(LIMITS[0], Math.round((+b || 50) / 5) * 5)), cleanRules = (m = {}) => ({ l9: 1, mode: m.mode === 'bang' ? 'bang' : 'all', n: [2, 3, 5, 6].includes(+m.n) ? +m.n : 4, bet: cleanBet(m.bet) });
  // The worst round: 2 times the bet, and for the bangka that to everybody. To sit down: enough for two such rounds, or to be the bangka once
  const need = (bet, bangka, n) => bet * 2 * (bangka ? n - 1 : 1), needCoins = r => r.bet * 2, minCoins = r => Math.max(needCoins(r) * 2, r.mode === 'bang' ? need(r.bet, true, r.n) : 0), startCoins = r => Math.max(1000, r.bet * 20);
  const mix = (a, rnd) => { for (let i = a.length - 1; i > 0; i--) { const j = Math.min(i, Math.floor(rnd() * (i + 1))); [a[i], a[j]] = [a[j], a[i]]; } return a; };
  const deck = rnd => mix([0, 1, 2, 3].flatMap(s => Array.from({ length: 9 }, (_, r) => s * 13 + r)), rnd);

  // Who pays what. bank: the bangka, or -1. have: everybody's coins, nobody goes below zero.
  // Normal: the best hand takes the pot, the same best hands share it. A Lucky 9 gets the bet once more from everybody.
  // Bangkaan: the same points, and the bangka wins. He first gets what the losers pay, and then pays the winners, starting on his left
  function settle(H, bank, bet, have) {
    const n = H.length, S = H.map(score), top = Math.max(...S), won = []; let got;
    if (bank < 0) {
      H.forEach((_, i) => { if (S[i] === top) won.push(i); }); const pay = S.map((s, i) => Math.min(bet * (top === 10 && s < 10 ? 2 : 1), have ? have[i] : Infinity)), all = sum(pay);
      got = pay.map(x => -x); won.forEach((i, k) => { got[i] += Math.floor(all / won.length) + (k < all % won.length ? 1 : 0); });
    } else {
      got = S.map((s, i) => (i === bank ? 0 : s > S[bank] ? bet * (s === 10 ? 2 : 1) : -Math.min(bet * (S[bank] === 10 ? 2 : 1), have ? have[i] : Infinity)));
      let left = (have ? have[bank] : Infinity) - sum(got.filter(g => g < 0)); for (let k = 1; k < n; k++) { const i = (bank + k) % n; if (got[i] > 0) { won.push(i); got[i] = Math.min(got[i], left); left -= got[i]; } }
      got[bank] = -sum(got) || 0; if (got[bank] > 0) won.push(bank);
    }
    return { pts: H.map(points), nine: H.map(nine), got: got.map(g => g || 0), won };
  }

  // ---------- a match ----------
  // phase play: everybody decides at the same time. Then, in Bangkaan, phase bank: the bangka decides. hit: took a third card. done: has decided, and has seen that card
  const createMatch = ({ names, rules, bank = 0 }) => ({ game: 'lucky', phase: 'over', round: 0, moves: 0, mode: rules.mode, bet: rules.bet, bank: rules.mode === 'bang' ? bank : -1, deck: [], result: null, log: [], players: names.map(name => ({ name, chips: 0, wins: 0, hand: [], hit: false, done: false })) });
  const note = (st, t) => { st.log.push(t); if (st.log.length > 60) st.log.shift(); };
  function startRound(st, rnd = Math.random) {
    const P = st.players, n = P.length; st.deck = deck(rnd); P.forEach(p => Object.assign(p, { hand: [], hit: false, done: false })); for (let k = 0; k < 2; k++) P.forEach(p => p.hand.push(st.deck.pop())); Object.assign(st, { phase: 'play', round: st.round + 1, moves: 0, result: null });
    if (st.bank >= 0) { // the next player who can pay everybody double. Nobody can: whoever has the most
      const from = st.round === 1 ? st.bank : st.bank + 1, order = P.map((_, k) => (from + k) % n); st.bank = order.find(i => P[i].chips >= need(st.bet, true, n)) ?? order.reduce((a, i) => (P[i].chips > P[a].chips ? i : a)); note(st, `Round ${st.round}: ${P[st.bank].name} ${P[st.bank].name === 'You' ? 'are' : 'is'} the bangka`);
    } else note(st, `Round ${st.round}`);
  }
  const actors = st => (st.phase === 'play' ? st.players.map((_, i) => i).filter(i => i !== st.bank && !st.players[i].done) : st.phase === 'bank' && !st.players[st.bank].done ? [st.bank] : []);
  function check(st, i, a) {
    const p = st.players[i]; if (!['play', 'bank'].includes(st.phase)) return 'The round is over.'; if (!p || p.done) return 'You have decided already.'; if (!actors(st).includes(i)) return 'You’re the bangka: you decide last.';
    if (a.type === 'open') return p.hit ? '' : 'Take a card first.'; if (a.type !== 'hit' && a.type !== 'good') return 'That move is not possible.'; if (p.hit) return 'Only one more card.'; return a.type === 'hit' && nine(p.hand) ? 'You have a Lucky 9!' : '';
  }
  // hit: one more card. Its owner first looks at it, and then says open. Computers do both at once (open: true)
  function apply(st, i, a) {
    const P = st.players, p = P[i]; st.moves++; if (a.type === 'hit') { p.hand.push(st.deck.pop()); p.hit = true; note(st, `${p.name}: Hirit`); } else if (a.type === 'good') note(st, `${p.name}: Good`); if (a.type !== 'hit' || a.open) p.done = true;
    if (actors(st).length) return {}; if (st.phase === 'play' && st.bank >= 0) { st.phase = 'bank'; return {}; }
    const r = settle(P.map(q => q.hand), st.bank, st.bet, P.map(q => q.chips)); r.got.forEach((g, k) => { P[k].chips += g; if (g > 0) P[k].wins++; }); st.result = r; st.phase = 'over';
    note(st, P.map((q, k) => `${q.name} ${r.pts[k]}${r.nine[k] ? ' (Lucky 9)' : ''}${r.got[k] ? ` ${r.got[k] > 0 ? '+' : '−'}${Math.abs(r.got[k])}` : ''}`).join(', ')); return { over: true };
  }
  // A computer only knows its own cards: one more card with 4 or less, and now and then with 5
  function chooseAction(st, i, level, rnd = Math.random) { const p = st.players[i], n = points(p.hand); return p.hit ? { type: 'open' } : n < 5 || n === 5 && rnd() < 0.5 ? { type: 'hit', open: true } : { type: 'good' }; }
  const timeUp = (st, i) => chooseAction(st, i, 'normal', () => 0); // the time is up: the game decides, as well as it can
  return { LIMITS, val, points, nine, score, label, cleanBet, cleanRules, need, needCoins, minCoins, startCoins, deck, settle, createMatch, startRound, actors, check, apply, chooseAction, timeUp, sum };
})();
// One online table: Tong-its with three seats, Pusoy Dos with three or four, Pusoy ("rows") with two to four, the Color Game with two to six, Bingo with up to twenty, Unggoy with three to six, or Lucky 9 with two to six. Pure logic: no network and no clock of its own, so the server, the tests
// and the preview all run the same code. The room deals, checks every move and never sends anyone another player's cards.
//
// Besides the seats there are viewers, with an id like 'v1' in place of a seat number. They see the table but no hands.
// host = { now(), send(seat, msg), wake(time or null), save(data or null), alive(seat), random(),
//          pay([{ pid, delta, round }]), drop(seat, reason), list(code, table or null) }
// list: what the list of open tables shows about a public room. A private room is never listed.
// host.pay with delta 0 asks the bank for the wallet again, in line behind the other payments.
// Coins: a person's chips at the table are the coins in their wallet. Every change goes to the bank through host.pay.
// Rounds count when at least two real people sit at the table. Otherwise it is practice and the wallets stay as they are.
const TongitsRoom = ((E, P, W, C, N, U, Y) => {
  'use strict';
  const AWAY = 30e3;          // a player who is gone this long is played by the computer until they return
  const TURN = 30e3, FIGHT = 15e3; // time for a whole turn, and to answer a fight. After that the computer does it
  const MISSED = 2;           // this many missed turns in a row: the player counts as away until they touch the screen
  const GRACE = 600;          // for slow connections
  const LOBBY_KEEP = 10 * 60e3; // before the match, a seat is kept this long (people leave the page to send the link)
  const ROOM_KEEP = 24 * 3600e3; // an abandoned room disappears after a day
  const BOT = 1000, DEAL = 2200, NEXT = 5e3; // NEXT: how long the results stay
  const BORROW = 20e3;        // extra time on the results when someone has no coins left, to visit Mang Jun
  const SLOW = 180e3;         // room without a timer: after this long the others may let the computer play one turn
  const HOST_AWAY = 120e3;     // a local room: this long after the creator left the screen, friends hear that they are no longer online
  const VIEWERS = 10;
  const BOTS = ['Cardo', 'Birut', 'Lito', 'Boyet', 'Nene', 'Dodong', 'Caloy', 'Luz', 'Efren', 'Nardo', 'Belen', 'Tonyo', 'Jomar', 'Pia', 'Andoy', 'Berto', 'Gina', 'Kiko', 'Rico', 'Mila'];
  const STEP = 4e3, LAST = 3e3; // Bingo: a number every four seconds, and the last chance after someone has bingo
  const CODE = /^[A-HJ-NP-Z2-9]{5}$/; // no I, O, 0 or 1: they look alike
  const int = (v, lo, hi, d) => (Number.isFinite(+v) ? Math.min(hi, Math.max(lo, Math.round(+v))) : d);
  const cleanName = n => String(n ?? '').replace(/[\u0000-\u001f\u007f-\u009f\u200b-\u200f\u2028-\u202e\u2060-\u206f<>]/g, '').replace(/\s+/g, ' ').trim().slice(0, 12).trim();
  // chat: one line, without invisible characters that could mix up the screen
  const cleanSay = t => [...String(t ?? '').slice(0, 400).replace(/[\u0000-\u001f\u007f-\u009f\u200b\u200c\u200e\u200f\u2028-\u202e\u2060-\u206f]/g, ' ').replace(/\s+/g, ' ').trim()].slice(0, 80).join('').trim();
  const startChips = (base, ante) => Math.max(1000, base * 100, ante * 20);
  // What a room has to know about a game. A new game gets its own entry here, and a view() of its table for each player.
  // rules: checks the amounts from the phone. min: coins to sit down. floor: coins for one more round. late: what happens when the time is up
  const GAMES = {
    tongits: {
      E, seats: () => 3, min: r => E.minCoins(r), floor: r => r.ante, chips: r => startChips(r.base, r.ante), late: null,
      rules: m => { const base = int(m.base, 1, 1000, 10), ante = Math.round(int(m.ante, 5, 5000, 50) / 5) * 5; return { base, ante, laban: int(m.laban, 1, 2000, base * 2), tongits: int(m.tongits, 1, 2000, base * 2), ace: int(m.ace, 0, 1000, base), special: int(m.special, 0, 5000, ante) }; },
      match: (names, r, rnd) => E.createMatch({ names, dealer: Math.floor(rnd() * 3), rules: { ...r, noDebt: true }, seed: 1 })
    },
    pusoy: {
      E: P, seats: m => (+m.n === 3 ? 3 : 4), min: r => P.minCoins(r), floor: r => P.needCoins(r), chips: r => P.startCoins(r), late: P.timeUp,
      rules: m => P.cleanPay(m), match: (names, r) => P.createMatch({ names, pay: r })
    },
    // Everybody sets the cards at the same time, within a minute. show: how long the phones need to open the rows, before the results
    rows: {
      E: W, seats: m => W.cleanRules(m).n, min: r => W.minCoins(r), floor: r => W.needCoins(r), chips: r => W.startCoins(r), late: W.timeUp, turn: 60e3, show: S => (S.result.fast ? 3000 : 8500),
      rules: m => W.cleanRules(m), match: (names, r, rnd) => W.createMatch({ names, rules: r, bank: Math.floor(rnd() * names.length) })
    },
    // Everybody puts chips down at the same time, then the bangka rolls. show: how long the dice fall
    color: {
      E: C, seats: m => C.cleanRules(m).n, min: r => C.minCoins(r), floor: r => C.needCoins(r), chips: r => C.startCoins(r), late: C.timeUp, turn: 25e3, show: () => 2300,
      rules: m => C.cleanRules(m), match: (names, r, rnd) => C.createMatch({ names, rules: r, bank: Math.floor(rnd() * names.length) })
    },
    // Everybody buys cards at the same time. After that nobody has a turn: the room calls the numbers. show: a moment for "Bingo!"
    bingo: {
      E: N, seats: m => N.cleanRules(m).n, min: r => N.minCoins(r), floor: r => N.needCoins(r), chips: r => N.startCoins(r), late: N.timeUp, turn: 20e3, show: () => 1200,
      rules: m => N.cleanRules(m), match: (names, r) => N.createMatch({ names, rules: r })
    },
    // One player at a time takes a card from the next. deal: the phones show the pairs going away. think: how long a computer takes, so a person can bluff. show: the last card flies
    unggoy: {
      E: U, seats: m => U.cleanRules(m).n, min: r => U.minCoins(r), floor: r => U.needCoins(r), chips: r => U.startCoins(r), late: U.timeUp, deal: 7e3, show: () => 2600,
      think: (S, seats) => { const alive = i => seats[i].kind === 'human' && seats[i].on && !seats[i].left; return U.inn(S).some(alive) ? (alive(U.target(S)) ? 4800 : 1900) : 900; },
      rules: m => U.cleanRules(m), match: (names, r, rnd) => U.createMatch({ names, rules: r, first: Math.floor(rnd() * names.length) })
    },
    // Everybody decides at the same time, then the bangka. A third card comes at once, so its owner gets PEEK more to look at it. show: the cards open one by one
    lucky: {
      E: Y, seats: m => Y.cleanRules(m).n, min: r => Y.minCoins(r), floor: r => Y.needCoins(r), chips: r => Y.startCoins(r), late: Y.timeUp, turn: 25e3, deal: 2800, think: () => 1100, show: S => 2300 + S.players.length * 550,
      rules: m => Y.cleanRules(m), match: (names, r, rnd) => Y.createMatch({ names, rules: r, bank: Math.floor(rnd() * names.length) })
    }
  };
  const PEEK = 12e3, BANK = 20e3; // Lucky 9: time to look at a third card, and for the bangka to decide
  const OLD = 'Pusoy Dos rooms are only for phones, with the newest version of the game.', OLDER = 'Pusoy rooms are only for phones, with the newest version. Close the game completely and open it again.', OLDEST = 'Color Game rooms are only for phones, with the newest version. Close the game completely and open it again.', NEWEST = 'Bingo rooms are only for phones, with the newest version. Close the game completely and open it again.', NEW6 = 'Unggoy rooms are only for phones, with the newest version. Close the game completely and open it again.', NEW7 = 'Lucky 9 rooms are only for phones, with the newest version. Close the game completely and open it again.', ROLL = 12e3; // ROLL: time for the bangka to roll the dice
  const tooOld = (g, m) => (g === 'pusoy' && !m.pd ? OLD : g === 'rows' && !(+m.rw >= 2) ? OLDER : g === 'color' && !(+m.cg >= 1) ? OLDEST : g === 'bingo' && !(+m.bg >= 1) ? NEWEST : g === 'unggoy' && !(+m.ug >= 1) ? NEW6 : g === 'lucky' && !(+m.lk >= 1) ? NEW7 : ''); // pd, rw: what this phone can show. rw 2: the pot in parts and fouls (v3.11)

  class Room {
    constructor(host, data) { this.h = host; this.d = data && data.v === 2 ? data : null; this.talk = new Map(); } // rooms from before v2.2 had no coins
    get exists() { return !!this.d; }
    get game() { return GAMES[(this.d && this.d.game) || 'tongits']; }
    get n() { return this.d.seats.length; }
    get all() { return this.d.seats.map((_, i) => i); }
    min() { return this.game.min(this.rules()); }

    // ---------- coming and going ----------
    // Returns { seat } or { error }. m.pid and m.coins come from the bank, never from the phone
    join(m, code) {
      const now = this.h.now(), token = String(m.token || '');
      if (token.length < 16 || token.length > 64 || !m.pid) return { error: 'Please update the game and try again.' };
      const g = ['pusoy', 'rows', 'color', 'bingo', 'unggoy', 'lucky'].includes(m.game) ? m.game : 'tongits', kind = GAMES[g], rules = kind.rules(m.meet ? {} : m); // meet: two people who found each other, always the Normal amounts
      const poor = n => (m.coins < n ? { error: `You need ${n} coins for this table. You have ${m.coins}.` } : null);
      if (!this.d) {
        if (!m.create) return { error: 'There is no room with that code.' };
        if (tooOld(g, m)) return { error: tooOld(g, m) };
        const local = m.local === true && !m.meet; if (!local && poor(kind.min(rules))) return poor(kind.min(rules)); // a local room starts with practice coins
        if (m.timer === false && m.open !== true) rules.timer = false; // public rooms always have the timer
        this.d = { v: 2, code, ...(g !== 'tongits' ? { game: g } : { base: rules.base, ante: rules.ante }), rules, open: m.open === true || !!m.meet, ...(m.meet ? { meet: 1 } : {}), born: now, host: 0, seats: Array(kind.seats(m.meet ? {} : m)).fill(null), S: null, ready: [], movedAt: now, auto: null, dealt: 0, ends: 0, counts: false, hold: null, ...(local ? { local: 1 } : {}) };
      } else if (m.create && !(m.meet && this.d.meet) && !(m.local === true && this.d.seats.some(s => s && (s.token === token || s.next && s.next.token === token)))) return { taken: true };
      if (tooOld(this.d.game, m)) return { error: tooOld(this.d.game, m) };
      const d = this.d, name = cleanName(m.name) || 'Player';
      const same = s => s && s.kind === 'human' && (s.token === token || s.pid === m.pid);
      let i = d.seats.findIndex(s => same(s) || s && same(s.next));
      if (i >= 0) { // the same person again, also from another phone with the same wallet
        const s = same(d.seats[i]) ? d.seats[i] : d.seats[i].next;
        Object.assign(s, { on: true, left: false, since: now, token, eyes: !!m.eyes, lr: m.lr === true }); if (!d.S && Number.isFinite(m.coins)) { s.coins = m.coins; s.debt = m.debt || 0; } if (s === d.seats[i]) this.here(i);
        if (d.local && i === d.host && d.tell) { d.tell.forEach(p => this.bell(p, 'back', s.name)); delete d.tell; } // the creator is back
        return { seat: i };
      }
      if (d.local && d.seats[d.host]) {
        const h = d.seats[d.host]; this.peek();
        if (this.hostGone()) { if (poor(this.min())) return poor(this.min()); this.miss(m.pid, name); if (m.tell === true && !(d.tell || []).includes(m.pid)) d.tell = [...(d.tell || []), m.pid].slice(-10); if (now - (d.rung || 0) > 60e3) { d.rung = now; this.bell(h.pid, 'missed', name); } this.plan(); return { error: (m.tell === true ? 'told|' : 'away|') + h.name }; }
        if (m.ask === true && d.open) return this.knock(m, name, token);
      }
      i = d.seats.findIndex(s => !s);
      if (i < 0) i = d.seats.findIndex(s => (s.kind === 'bot' || s.left) && !s.next); // a friend takes the computer's place
      if (i < 0) return { error: 'This room is full.' };
      if (!(d.local && m.create) && poor(this.min())) return poor(this.min());
      const me = { kind: 'human', name: this.freeName(name, i), token, pid: m.pid, coins: m.coins, debt: m.debt || 0, on: true, since: now, eyes: !!m.eyes, lr: m.lr === true }; // lr: this phone can go on alone, with the room on the phone. eyes: this game can show a live table to someone who waits
      if (this.viewers.some(w => w.ask && w.pid === m.pid)) d.viewers = this.viewers.filter(w => w.pid !== m.pid);
      if (d.S) d.seats[i].next = me; // sits down when the next round starts
      else d.seats[i] = me;
      if (!d.seats[d.host] || d.seats[d.host].kind !== 'human') d.host = i;
      if (d.local && i !== d.host) { d.peek = now; if (!d.seats[d.host].on && now - (d.rung || 0) > 60e3) { d.rung = now; this.bell(d.seats[d.host].pid, 'in', me.name); } }
      if (d.meet && !d.S && this.people().length > 1) d.meetAt = now + 2500; // both are here: it starts by itself
      return { seat: i };
    }
    // ---------- a local room (v3.12): the creator plays the computer on their own phone, and the room only waits. Nothing is dealt here ----------
    bell(to, kind, from) { if (this.h.bell) this.h.bell({ to, kind, from, code: this.d.code, game: this.d.game || 'tongits' }); }
    peek() { const d = this.d, h = d.seats[d.host]; d.peek = this.h.now(); if (h && h.on && !this.h.alive(d.host)) { h.on = false; h.since = this.h.now() - 30e3; return true; } return false; } // a phone can vanish without saying goodbye
    hostGone() { const h = this.d.seats[this.d.host]; return !h.on && this.h.now() - h.since > HOST_AWAY; }
    miss(pid, name) { const d = this.d; d.missed = [...(d.missed || []).filter(x => x.pid !== pid), { pid, name, at: this.h.now() }].slice(-5); }
    // Someone found the room in Open tables: the creator decides
    knock(m, name, token) {
      const d = this.d; let w = this.viewers.find(x => x.token === token || x.pid === m.pid);
      if (!w) { if (this.viewers.length >= VIEWERS) return { error: 'This room is busy. Try again later.' }; d.vn = (d.vn || 0) + 1; w = { id: 'v' + d.vn }; d.viewers = [...this.viewers, w]; }
      if (m.coins < this.min()) { d.viewers = this.viewers.filter(x => x !== w); return { error: `You need ${this.min()} coins for this table. You have ${m.coins}.` }; }
      Object.assign(w, { token, pid: m.pid, name, coins: m.coins, debt: m.debt || 0, lr: m.lr === true, ask: 1 }); return { seat: w.id };
    }
    answer(m) {
      const d = this.d, w = this.viewers.find(x => x.id === m.id && x.ask); if (!w) return; d.viewers = this.viewers.filter(x => x !== w);
      const r = m.yes === true ? this.join({ name: w.name, token: w.token, pid: w.pid, coins: w.coins, debt: w.debt, lr: w.lr, eyes: true, pd: true, rw: 2, cg: 1, bg: 1, ug: 1, lk: 1 }) : { error: 'busy|' + d.seats[d.host].name };
      if (r.error) this.h.drop(w.id, r.error); else this.h.move(w.id, r.seat, w.pid); this.sync();
    }
    // The creator is ready: the empty seats get computers, and the first round is dealt. False when nobody is waiting any more
    go(i) {
      const d = this.d; if (!d || !d.local || i !== d.host || d.S || !this.people().some(s => s !== d.seats[i] && s.on)) return false;
      if (d.seats[i].coins < this.min()) { this.h.send(i, { t: 'err', m: `You need ${this.min()} coins for this table.` }); return false; }
      d.seats.forEach((s, k) => { if (s && k !== i && !s.on) d.seats[k] = null; }); this.all.forEach(k => { if (!d.seats[k]) this.addBot(k); });
      delete d.local; delete d.missed; delete d.tell; this.viewers.forEach(w => { delete w.ask; }); this.begin(); return true;
    }
    // Only one person is left: the room goes back to their phone. The Hit Pot waits for the next round with friends
    toLocal() {
      const d = this.d, S = d.S; if (!d.hold && S.pot !== undefined) d.hold = { pot: S.pot, streak: S.streak };
      d.seats = d.seats.map(s => (s.kind === 'human' ? s : null)); Object.assign(d, { S: null, local: 1, counts: false, ready: [], auto: null, dealt: 0, ends: 0, movedAt: this.h.now() }); delete d.meet; this.sync();
    }
    // ---------- viewers ----------
    get viewers() { return (this.d && this.d.viewers) || []; }
    get timed() { return this.rules().timer !== false; }
    freeSeat() { return this.d.seats.some(s => !s || (s.kind === 'bot' || s.left) && !s.next); }
    watch(m) {
      const d = this.d, token = String(m.token || ''); if (!d) return { error: 'There is no room with that code.' };
      if (token.length < 16 || token.length > 64 || !m.pid) return { error: 'Please update the game and try again.' };
      if (tooOld(d.game, m)) return { error: tooOld(d.game, m) };
      const same = s => s && s.kind === 'human' && (s.token === token || s.pid === m.pid);
      if (d.seats.some(s => same(s) || s && same(s.next))) return this.join(m); // they have a seat here already
      let w = this.viewers.find(x => x.token === token);
      if (!w) {
        if (this.viewers.length >= VIEWERS) d.viewers = this.viewers.filter(x => this.h.alive(x.id));
        if (this.viewers.length >= VIEWERS) return { error: `${VIEWERS} people are watching this table already.` };
        d.vn = (d.vn || 0) + 1; w = { id: 'v' + d.vn, token, pid: m.pid, name: '' }; d.viewers = [...this.viewers, w];
      }
      w.name = cleanName(m.name) || 'Player';
      return { seat: w.id };
    }
    // A viewer takes a free seat. m: their wallet, from the bank
    sit(id, m) {
      const w = this.viewers.find(x => x.id === id); if (!w) return { error: 'Please open the table again.' };
      if (!this.freeSeat()) return { error: 'Someone else took that seat.' };
      const r = this.join({ name: w.name, token: w.token, pid: w.pid, coins: m.coins, debt: m.debt, eyes: true, pd: true, rw: 2, cg: 1, bg: 1, ug: 1, lk: 1 });
      if (!r.error) this.d.viewers = this.viewers.filter(x => x !== w);
      return r;
    }
    stopWatching(id) { const n = this.viewers.length; if (!n) return; this.d.viewers = this.viewers.filter(x => x.id !== id); if (this.d.viewers.length !== n) this.sync(); }
    // After a restart: forget viewers whose connection is gone
    prune(ids) { if (this.viewers.length) this.d.viewers = this.viewers.filter(x => ids.includes(x.id)); }

    // ---------- chat: passed on to everyone in the room, never saved ----------
    say(i, m) {
      const d = this.d, viewer = typeof i === 'string', s = viewer ? this.viewers.find(x => x.id === i) : this.person(i), t = cleanSay(m.m); if (!s || !t) return;
      if (d.open && !E.CHAT.emoji.concat(E.CHAT.quick).includes(t)) return this.h.send(i, { t: 'err', m: 'In a public room you can only use the ready-made messages.' });
      const now = this.h.now(), last = (this.talk.get(s.token) || []).filter(x => now - x < 15e3);
      if (last.length >= 6 || now - last[last.length - 1] < 500) return this.h.send(i, { t: 'err', m: 'Not so fast! Wait a moment.' });
      this.talk.set(s.token, [...last, now]);
      const out = viewer || d.S && s !== d.seats[i], to = (id, v) => this.h.send(id, { t: 'say', p: out ? 'w' : (i - v + this.n) % this.n, n: s.name, m: t, ...(id === i ? { me: true } : {}) });
      this.all.forEach(v => { const p = this.person(v); if (p && p.on) to(v, v); });
      this.viewers.forEach(w => to(w.id, 0));
    }
    rules() { const d = this.d; return d.rules || { base: d.base, ante: d.ante }; } // rooms from before v2.3 have two amounts
    // Public rooms: names, amounts and free seats for the list, while someone is there. Called after every change
    listing() {
      const d = this.d, P = d && d.open ? this.people() : [];
      return (d.local ? d.seats[d.host] && d.seats[d.host].on : P.some(s => s.on)) ? { people: P.map(s => s.name), rules: this.rules(), min: this.min(), playing: !!d.S || !!d.local, ...(d.game ? { game: d.game, n: this.n } : {}), ...(this.viewers.length ? { viewers: this.viewers.length } : {}) } : null;
    }
    announce() {
      const d = this.d; if (!d || !d.open || !this.h.list) return;
      const x = this.listing(), t = JSON.stringify(x); if (t !== (d.listed ?? 'null')) { d.listed = t; this.h.list(d.code, x); }
    }
    // What anyone with the code may see before sitting down
    look() {
      const d = this.d; if (!d) return { room: false };
      return { room: true, open: !!d.open, host: (d.seats[d.host] || {}).name || '', rules: this.rules(), min: this.min(), ...(d.game ? { game: d.game, n: this.n } : {}), playing: !!d.S, ...(d.local ? { local: true, away: !!d.seats[d.host] && this.hostGone() } : {}), full: !this.freeSeat(), watch: !d.local };
    }
    // The person behind a seat: the player, or whoever is waiting to sit there
    person(i) { const s = this.d && this.d.seats[i]; return !s ? null : s.kind === 'human' && !s.left ? s : s.next || null; }
    people() { return this.all.map(i => this.person(i)).filter(Boolean); }
    freeName(name, i) {
      if (/^you$/i.test(name)) name = 'Player';
      const used = this.d.seats.flatMap((s, k) => (s ? [k !== i && s.name, s.next && s.next.name] : [])).filter(Boolean).map(n => n.toLowerCase());
      let n = name, k = 2;
      while (used.includes(n.toLowerCase())) n = name.slice(0, 10) + ' ' + k++;
      return n;
    }
    addBot(i) { this.d.seats[i] = { kind: 'bot', name: this.freeName(BOTS.find(b => !this.d.seats.some((s, k) => s && k !== i && s.name === b)) || 'Computer', i), on: true, since: this.h.now() }; }
    // The computer gets the seat for good, with its own coins
    toBot(i) {
      const d = this.d; d.seats[i] = null; this.addBot(i); d.S.players[i].name = d.seats[i].name; d.S.players[i].chips = 0;
      for (const x of [d.S, d.hold]) if (x && x.streak && x.streak.p === i) x.streak = { p: null, n: 0 };
      d.ready = d.ready.filter(x => x !== i); if (d.auto === i) d.auto = null;
    }
    gone(i) { if (typeof i === 'string') return this.stopWatching(i); const s = this.person(i); if (s && s.on) { s.on = false; s.since = this.h.now(); this.sync(); } }
    // Leaving during a round: the computer finishes it with that person's coins. After that the seat is free
    leave(i) {
      const d = this.d, s = d && this.person(i); if (!s) return;
      if (d.local && i === d.host) { this.all.forEach(k => { const p = k !== i && this.person(k); if (p && p.on) this.h.drop(k, `${s.name} closed the room.`); }); return this.close(); }
      if (d.local && d.seats[d.host] && !d.seats[d.host].on) this.miss(s.pid, s.name);
      if (!d.S) d.seats[i] = null;
      else if (s !== d.seats[i]) delete d.seats[i].next;
      else if (d.S.phase === 'over') this.toBot(i);
      else { s.left = true; s.on = false; s.since = d.movedAt = this.h.now(); }
      if (!this.people().length) return this.close();
      this.newHost(); if (!this.checkReady()) this.sync();
    }
    close() { const d = this.d; if (d && d.open && this.h.list) this.h.list(d.code, null); const W = this.viewers; this.d = null; W.forEach(w => this.h.drop(w.id, 'Everyone has left the table.')); this.h.save(null); this.h.wake(null); }
    newHost() { const d = this.d, ok = i => { const s = d.seats[i]; return s && s.kind === 'human' && !s.left; }; if (!ok(d.host)) d.host = this.all.find(i => ok(i) && d.seats[i].on) ?? this.all.find(ok) ?? d.host; }
    // If the creator is away, anyone at the table may act for them, so nobody gets stuck
    isHost(i) { const d = this.d, h = d.seats[d.host]; return i === d.host || !h || !h.on; }

    // ---------- messages from a player ----------
    message(i, m) {
      if (typeof i === 'string') { if (m && m.t === 'leave') this.stopWatching(i); else if (m && m.t === 'say') this.say(i, m); return; } // viewers can do nothing else
      const d = this.d, s = d && this.person(i); if (!s || !m) return;
      const fail = t => this.h.send(i, { t: 'err', m: t });
      if (m.t === 'leave') return this.leave(i);
      if (m.t === 'say') return this.say(i, m);
      if (d.S && s !== d.seats[i]) return; // still waiting for a seat
      if (m.t === 'coins') { const now = this.h.now(); if (now - (s.asked || 0) > 800) { s.asked = now; this.h.pay([{ pid: s.pid, delta: 0, round: 0 }]); } return; } // after a gift or a loan
      if (m.t === 'here') { if (s.idle) { this.here(i); this.sync(); } return; }
      if (d.local) { // only the creator can do something here
        if (i !== d.host) return; if (m.t === 'go') { if (!this.go(i)) this.sync(); } else if (m.t === 'in') this.answer(m);
        else if (m.t === 'seen') { delete d.missed; this.plan(); } else if (m.t === 'call') { const x = (d.missed || []).find(y => y.at === m.at); if (x) { this.bell(x.pid, 'back', s.name); d.missed = d.missed.filter(y => y !== x); this.plan(); } } return;
      }
      if (!d.S) { // waiting room
        const k = int(m.seat, 0, this.n - 1, -1);
        if (m.t === 'bot' || m.t === 'nobot' || m.t === 'start') {
          if (!this.isHost(i)) return fail('Only the person who made the room can do that.');
          if (m.t === 'bot' && k >= 0 && !d.seats[k]) this.addBot(k);
          else if (m.t === 'nobot' && k >= 0 && d.seats[k] && d.seats[k].kind === 'bot') d.seats[k] = null;
          else if (m.t === 'start') {
            if (!d.seats.every(Boolean)) return fail(`You need ${['two', 'three', 'four', 'five', 'six'][this.n - 2] || this.n} players. Add a computer player to an empty seat.`);
            return this.begin();
          }
          this.sync();
        }
        return;
      }
      if (m.t === 'pt') { // Unggoy: my finger moves over the cards, everybody sees it. Nothing is kept or saved
        const now = this.h.now(); if (d.game !== 'unggoy' || d.S.phase !== 'play' || d.S.turn !== i || now - (this.pt || 0) < 120) return; this.pt = now; const k = int(m.k, -1, d.S.players[U.target(d.S)].hand.length - 1, -1);
        this.all.forEach(v => { const p = this.person(v); if (v !== i && p && p.on) this.h.send(v, { t: 'pt', k }); }); this.viewers.forEach(w => this.h.send(w.id, { t: 'pt', k })); return;
      }
      if (m.t === 'act') {
        if (d.game === 'unggoy' && m.a && m.a.type !== 'take') { const now = this.h.now(); if (now - (s.fast || 0) < 250) return; s.fast = now; }
        const a = this.cleanAction(m.a), err = a ? this.game.E.check(d.S, i, a) : 'That move is not possible.';
        if (err) return fail(err);
        if (d.auto === i) d.auto = null;
        s.idle = false; s.missed = 0;
        return this.play(i, a);
      }
      if (m.t === 'nudge') { // no timer, and someone hasn't played for a long time: the computer plays this one turn
        const slow = this.slowOnes(i); if (!slow.length || this.h.now() < this.slowAt() - 500) return;
        slow.forEach(k => { d.seats.forEach((x, v) => { const p = this.person(v); if (x.kind === 'human' && p === x && p.on) this.h.send(v, { t: 'note', who: (k - v + this.n) % this.n }); }); });
        if (d.game === 'rows') return slow.forEach(k => { if (this.actors().includes(k)) this.play(k, W.chooseAction(d.S, k, 'hard')); });
        if (d.game === 'color' || d.game === 'bingo') return slow.forEach(k => { if (this.actors().includes(k)) this.play(k, this.game.late(d.S)); });
        if (d.game === 'lucky') return slow.forEach(k => { if (this.actors().includes(k)) this.play(k, Y.timeUp(d.S, k)); });
        if (d.S.phase !== 'fight') { d.auto = slow[0]; return this.tick(); }
        slow.forEach(k => { if (d.S.phase === 'fight' && d.S.fight.pending.includes(k)) this.play(k, E.chooseAction(d.S, k, 'normal', () => this.h.random())); });
        return;
      }
      if (m.t === 'next' && d.S.phase === 'over' && !d.ready.includes(i)) {
        s.idle = false; s.missed = 0;
        if (d.counts && s.coins < this.game.floor(this.rules())) return fail('You have no coins left for the next round.'); // a loan can still save the seat
        d.ready.push(i);
        if (!this.checkReady()) this.sync();
      }
    }
    // Rebuilds the action from scratch, so nothing unexpected reaches the rules
    cleanAction(a) {
      const card = c => Number.isInteger(c) && c >= 0 && c < 52;
      if (!a || typeof a !== 'object') return null;
      if (this.d.game === 'pusoy') return a.type === 'pass' ? { type: 'pass' } : a.type === 'play' && Array.isArray(a.cards) && a.cards.length <= 5 && a.cards.every(card) ? { type: 'play', cards: a.cards.slice() } : null;
      if (this.d.game === 'rows') return a.type === 'set' && Array.isArray(a.rows) && a.rows.length === 3 && a.rows.every(r => Array.isArray(r) && r.length <= 5 && r.every(card)) ? { type: 'set', rows: a.rows.map(r => r.slice()) } : null; // luck is for the room to say
      if (this.d.game === 'bingo') return a.type === 'bingo' ? { type: 'bingo' } : a.type === 'buy' && Number.isInteger(a.n) && a.n >= 0 && a.n <= 4 ? { type: 'buy', n: a.n } : null;
      if (this.d.game === 'unggoy') return a.type === 'mix' ? { type: 'mix' } : (a.type === 'take' || a.type === 'up') && Number.isInteger(a.at) && a.at >= -1 && a.at < 52 ? { type: a.type, at: a.at } : null;
      if (this.d.game === 'lucky') return ['hit', 'good', 'open'].includes(a.type) ? { type: a.type, ...(a.open === true ? { open: true } : {}) } : null;
      if (this.d.game === 'color') return a.type === 'roll' ? { type: 'roll' } : a.type === 'bet' && Array.isArray(a.bets) && a.bets.length === 6 && a.bets.every(x => Number.isInteger(x) && x >= 0 && x <= 5000) ? { type: 'bet', bets: a.bets.slice() } : null;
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
      else if (this.actors().includes(i)) { d.movedAt = now; d.ends = d.game === 'rows' ? Math.max(d.ends, now + TURN) : d.game === 'color' || d.game === 'lucky' ? Math.max(d.ends, now + ROLL) : d.game === 'bingo' ? Math.max(d.ends, now + ROLL) : now + (d.S.phase === 'fight' ? FIGHT : TURN); }
    }

    // ---------- the match ----------
    begin() { const d = this.d; d.S = this.game.match(d.seats.map(x => x.name), this.rules(), () => this.h.random()); this.deal(); }
    meetNow() { const d = this.d; d.meetAt = 0; if (this.people().filter(s => s.on).length < 2) return this.sync(); this.all.forEach(i => { if (!d.seats[i]) this.addBot(i); }); this.begin(); }
    // ---------- for the owner's admin screen ----------
    info() { const d = this.d; return !d ? {} : { code: d.code, game: d.game || 'tongits', open: !!d.open, born: d.born || 0, playing: !!d.S, people: this.people().map(s => s.name), bots: d.seats.filter(s => s && s.kind === 'bot').map(s => s.name), viewers: this.viewers.length }; }
    closeSoon(why) { const d = this.d; if (!d) return; if (d.S && d.S.phase !== 'over') { d.last = why; this.h.save(d); } else this.shutDown(why); } // the round finishes first
    shutDown(why) { this.all.forEach(i => { const s = this.person(i); if (s && s.on) this.h.drop(i, why); }); this.viewers.forEach(w => this.h.drop(w.id, why)); if (this.d) { this.d.viewers = []; this.close(); } }
    kick(pid) { const d = this.d; if (!d) return; const i = this.all.find(k => { const s = this.person(k); return s && s.pid === pid; }); if (i !== undefined) { this.h.drop(i, 'You can’t play online with this name.'); this.leave(i); } }
    deal() {
      if (this.d.last) return this.shutDown(this.d.last);
      const d = this.d, S = d.S, R = this.rules(), min = this.min(), add = Math.max(min, this.game.chips(R)), floor = this.game.floor(R);
      d.seats.forEach((s, i) => { // who is still here, who sits down
        const next = s.next; delete s.next;
        if (s.kind === 'human') {
          const why = s.left ? 'left' : !s.on || s.idle ? 'You were away, so you left the table. Your coins are safe.' : s.coins < floor ? 'You don’t have enough coins for the next round.' : '';
          if (why) { if (s.on) this.h.drop(i, why); this.toBot(i); }
        }
        if (next && next.on && d.seats[i].kind === 'bot') { this.toBot(i); d.seats[i] = next; S.players[i].name = next.name; }
      });
      const real = d.seats.filter(s => s.kind === 'human').length;
      if (!real) return this.close();
      this.newHost(); if (real === 1 && d.seats[d.host].lr) return this.toLocal();
      const was = d.counts; d.counts = real >= 2;
      if (!d.counts && !d.hold) { d.hold = S.pot !== undefined ? { pot: S.pot, streak: S.streak } : {}; if (S.pot !== undefined) S.pot = 0; if (S.streak) S.streak = { p: null, n: 0 }; d.seats.forEach((s, i) => { if (s.kind === 'human') S.players[i].chips = s.coins; }); }
      if (d.counts) { if (d.hold) { if (S.pot !== undefined) S.pot = d.hold.pot; if (S.streak) S.streak = d.hold.streak; d.hold = null; } d.seats.forEach((s, i) => { if (s.kind === 'human') S.players[i].chips = s.coins; }); }
      S.players.forEach((P, i) => { if (d.seats[i].kind === 'bot' || !d.counts) while (P.chips < min) P.chips += add; });
      this.game.E.startRound(S, () => this.h.random());
      d.ready = []; d.auto = null; d.movedAt = this.h.now(); d.dealt = 1; d.closed = 0; d.dealtAt = d.movedAt; d.ends = d.movedAt + this.dealMs + this.turnMs;
      if (d.game === 'bingo') { delete d.shout; d.seats.forEach((s, i) => { if (s.kind === 'bot') N.apply(S, i, N.chooseAction(S, i, 'normal', () => this.h.random()), () => this.h.random()); }); } // the computers buy at once
      this.commit(0);
      this.sync({ start: true, broke: [], add: 0, news: was !== d.counts || S.round === 1 });
    }
    // Sends every change in people's coins to the bank
    commit(round) {
      const d = this.d; if (!d.counts) return;
      const list = [];
      d.seats.forEach((s, i) => { if (s.kind === 'human') { const c = d.S.players[i].chips; list.push({ pid: s.pid, delta: c - s.coins, round }); s.coins = c; } });
      this.h.pay(list);
    }
    // The bank's answer: what is really in each wallet, for example after a daily gift
    paid(list) {
      const d = this.d; if (!d) return; let news = false;
      for (const x of list) {
        const i = d.seats.findIndex(s => s && s.kind === 'human' && s.pid === x.pid); if (i < 0) continue;
        const s = d.seats[i];
        if (x.gone && !s.left) { this.h.drop(i, 'You sat down in another room.'); this.leave(i); if (!this.d) return; continue; }
        if (x.debt !== undefined && (s.debt || 0) !== x.debt) { s.debt = x.debt; news = true; }
        if (s.coins !== x.coins) { s.coins = x.coins; if (d.counts) d.S.players[i].chips = x.coins; news = true; }
      }
      if (news) this.sync(); else this.h.save(this.d);
    }
    // Mang Jun took his part of a win: tell that player
    cuts(list) { for (const x of list) if (x.cut && this.d) { const i = this.d.seats.findIndex(s => s && s.kind === 'human' && s.pid === x.pid && !s.left); if (i >= 0) this.h.send(i, { t: 'jun', cut: x.cut, debt: x.debt }); } }
    // ---------- Bingo: the room calls the numbers ----------
    playBingo(i, a) {
      const d = this.d, S = d.S, now = this.h.now(), was = S.phase, rnd = () => this.h.random(), r = N.apply(S, i, a, rnd); d.dealt = 0; d.auto = null; if (was === 'buy') d.movedAt = now;
      if (d.shout) d.shout = d.shout.filter(x => x.i !== i);
      if (was === 'buy' && S.phase === 'call') {
        const B = N.buyers(S); if (B.length < 2 || !B.some(k => d.seats[k].kind === 'human')) { N.cancel(S); return this.roundOver({ p: i, a }); } // no person has a card: nobody has to wait for the computers
        d.shout = []; d.ends = now + 3000; this.commit(0);
      } else if (r.foul) this.commit(0);
      else if (r.bingo && was === 'call') { d.movedAt = now; d.ends = now + LAST; d.shout = this.shouters(500, 1200); }
      this.sync({ p: i, a: r.foul ? { type: 'foul' } : a });
    }
    // Computers, and the cards of people who left or lost their connection, never miss a bingo. After a moment, so people can be first
    shouters(from, more, all) { const d = this.d, S = d.S, now = this.h.now(); return this.all.filter(i => { const s = d.seats[i]; return (all || s.kind !== 'human' || s.left || !s.on) && !S.claims.includes(i) && N.hasBingo(S, i); }).map(i => ({ i, at: now + from + Math.floor(this.h.random() * more) })); }
    callNumber() {
      const d = this.d, S = d.S, now = this.h.now(), n = N.draw(S); d.movedAt = now; d.ends = now + STEP; if (n === null) { S.claims = N.buyers(S).filter(i => N.hasBingo(S, i)); return this.bingoOver(); }
      const last = S.out.length === 75; if (last) d.ends = now + STEP * 2; d.shout = this.shouters(1600, 1400); this.sync({ call: n });
    }
    bingoOver() { const d = this.d; d.movedAt = this.h.now(); N.finish(d.S); this.roundOver({ done: true }); }
    // The coins go to the wallets, and the next round starts by itself
    roundOver(ev) {
      const d = this.d; d.movedAt = this.h.now(); d.auto = null; delete d.shout; this.commit(1); const broke = d.counts && d.seats.some(s => s.kind === 'human' && s.on && !s.left && !s.idle && s.coins < this.game.floor(this.rules()));
      d.show = this.game.show(d.S); d.ends = d.movedAt + d.show + NEXT + (broke ? BORROW : 0); this.sync(ev);
    }
    // Shuffling, or pushing a card up, is not a turn: the clock goes on
    trick(i, a) { const d = this.d; U.apply(d.S, i, a, () => this.h.random()); this.sync({ p: i, a: { type: a.type } }); }
    get dealMs() { return this.game.deal || DEAL; }
    play(i, a) {
      if (this.d.game === 'unggoy' && a.type !== 'take') return this.trick(i, a);
      if (this.d.game === 'bingo') return this.playBingo(i, a);
      const d = this.d, before = d.S.turn;
      const phase = d.S.phase, r = d.game === 'color' || d.game === 'unggoy' ? this.game.E.apply(d.S, i, a, () => this.h.random()) : this.game.E.apply(d.S, i, a);
      d.movedAt = this.h.now(); d.dealt = 0; d.closed = r && r.closed ? 1 : 0; // closed: everyone passed, the phones show that for a moment
      if (d.game === 'rows' || d.game === 'lucky' || d.S.turn !== before || d.S.phase === 'over' || d.S.phase === 'fight') d.auto = null;
      if (d.S.phase === 'over') this.commit(1);
      if (d.S.phase === 'over') {
        const broke = d.counts && d.seats.some(s => s.kind === 'human' && s.on && !s.left && !s.idle && s.coins < this.game.floor(this.rules()));
        d.show = this.game.show ? this.game.show(d.S) : 0;
        d.ends = d.movedAt + (d.show || (d.S.result.hit ? 2100 : 950)) + NEXT + (broke ? BORROW : 0);
      }
      else if (d.S.phase === 'fight') { if (a.type === 'callFight') d.ends = d.movedAt + FIGHT; }
      else if (d.S.turn !== before) d.ends = d.movedAt + TURN;
      else if (d.S.phase !== phase) d.ends = d.movedAt + (d.game === 'lucky' ? BANK : ROLL); // the bangka rolls the dice, or decides last
      else if (d.game === 'lucky' && a.type === 'hit' && !a.open) d.ends = Math.max(d.ends, d.movedAt + PEEK);
      this.sync({ p: i, a: d.game === 'rows' ? { type: a.type } : a }); // never tell the others how someone set the cards
    }
    // The next round starts by itself when the time is up, or as soon as everyone who is here is ready
    checkReady() {
      const d = this.d; if (!d || !d.S || d.S.phase !== 'over' || !d.ready.length) return false;
      const here = d.seats.map((s, i) => i).filter(i => d.seats[i].kind === 'human' && d.seats[i].on && !d.seats[i].idle && !d.seats[i].left);
      if (!here.every(i => d.ready.includes(i))) return false;
      this.deal(); return true;
    }
    // Room without a timer: the people everyone is waiting for. v: who is asking, nobody can do it to themselves
    slowOnes(v) { const d = this.d, A = this.timed ? [] : this.actors(); return typeof v === 'string' || A.includes(v) ? [] : A.filter(i => { const s = d.seats[i]; return s.kind === 'human' && s.on && !s.left && d.auto !== i; }); }
    slowAt() { return this.d.movedAt + (this.d.dealt ? this.dealMs : 0) + SLOW; }
    get turnMs() { const S = this.d.S; return S && S.phase === 'roll' ? ROLL : S && S.phase === 'call' ? STEP : S && S.phase === 'last' ? LAST : S && S.phase === 'bank' ? BANK : this.game.turn || TURN; }
    actors() { const S = this.d.S; return !S || S.phase === 'over' ? [] : this.d.game === 'rows' ? W.actors(S) : this.d.game === 'color' ? C.actors(S) : this.d.game === 'bingo' ? N.actors(S) : this.d.game === 'lucky' ? Y.actors(S) : S.phase === 'fight' ? S.fight.pending.slice() : [S.turn]; }

    // When something has to happen without a player: returns { at, run }
    due() {
      const d = this.d; if (!d) return null;
      const people = this.people(), here = people.filter(s => s.on);
      const jobs = [];
      if (!here.length) {
        const since = Math.max(0, ...people.map(s => s.since));
        return { at: since + (d.S || d.local ? ROOM_KEEP : LOBBY_KEEP), run: () => this.close() };
      }
      if (!d.S && d.meetAt) jobs.push({ at: d.meetAt, run: () => this.meetNow() });
      if (!d.S) d.seats.forEach((s, i) => { if (s && s.kind === 'human' && !s.on) jobs.push({ at: s.since + (d.local ? i === d.host ? ROOM_KEEP : 60e3 : LOBBY_KEEP), run: () => this.leave(i) }); });
      if (d.local) { const h = d.seats[d.host]; if (h && h.on && here.length > 1) jobs.push({ at: (d.peek || 0) + 20e3, run: () => { if (this.peek()) this.sync(); else this.plan(); } }); } // someone is waiting: is the creator still there?
      if (!d.S) {}
      else if (d.S.phase === 'over') { if (d.last || here.some(s => !s.idle)) jobs.push({ at: d.ends || 0, run: () => this.deal() }); } // nobody watching: wait
      else if (d.game === 'bingo' && d.S.phase !== 'buy') { jobs.push({ at: d.ends, run: () => (d.S.phase === 'call' ? this.callNumber() : this.bingoOver()) }); (d.shout || []).forEach(x => jobs.push({ at: x.at, run: () => this.playBingo(x.i, { type: 'bingo' }) })); }
      else for (const i of this.actors()) {
        if (d.game === 'rows' && W.forced(d.S, i)) { jobs.push({ at: d.dealtAt + DEAL + 300, run: () => this.play(i, { type: 'luck' }) }); continue; } // luck shows itself
        const s = d.seats[i], start = d.movedAt + (d.dealt ? this.dealMs : this.game.think ? this.game.think(d.S, d.seats) : BOT) + (d.closed ? 1000 : 0);
        const auto = late => this.play(i, (late || (d.game === 'color' || d.game === 'bingo') && s.kind !== 'bot') && this.game.late ? this.game.late(d.S, i) : this.game.E.chooseAction(d.S, i, 'normal', () => this.h.random()));
        if (s.kind === 'bot' || s.left) jobs.push({ at: start, run: auto });
        else if (d.auto === i || s.idle) jobs.push({ at: start, run: () => { d.auto = i; auto(); } });
        else if (!s.on) jobs.push({ at: Math.max(start, this.timed ? Math.min(s.since + AWAY, d.ends || 0) : s.since + AWAY), run: () => { d.auto = i; auto(); } });
        else if (!this.timed) jobs.push({ at: Math.max(start + this.turnMs, d.look > d.movedAt ? d.look : 0), run: () => { // no clock: only look if the phone is still there, less and less often
          if (this.h.alive(i)) { const now = this.h.now(); d.look = now + Math.min(6e5, Math.max(6e4, now - d.movedAt)); return this.plan(); }
          s.on = false; s.since = this.h.now() - AWAY; d.auto = i; auto();
        } });
        else jobs.push({ at: (d.ends || d.movedAt + this.turnMs) + GRACE, run: () => { // time is up
          if (!this.h.alive(i)) { s.on = false; s.since = this.h.now() - AWAY; } // the phone vanished without saying goodbye
          else { s.missed = (s.missed || 0) + 1; s.idle = s.missed >= MISSED; }
          d.auto = i; auto(s.on && !s.idle);
        } });
      }
      return jobs.sort((a, b) => a.at - b.at)[0] || null;
    }
    tick() { const j = this.due(); if (j && this.h.now() >= j.at - 5) j.run(); else this.plan(); }
    plan() { const j = this.due(); this.h.wake(j ? j.at : null); if (this.d) this.h.save(this.d); }

    // ---------- what each player gets to see ----------
    // blind: someone who only watches gets nobody's hand, also not the one of seat v
    view(v, blind) {
      const S = this.d.S; if (!S) return null; if (this.d.game === 'pusoy') return this.viewPusoy(v, blind); if (this.d.game === 'rows') return this.viewRows(v, blind); if (this.d.game === 'color') return this.viewColor(v, blind); if (this.d.game === 'bingo') return this.viewBingo(v, blind); if (this.d.game === 'unggoy') return this.viewUnggoy(v, blind); if (this.d.game === 'lucky') return this.viewLucky(v, blind);
      const at = i => (i === null || i === undefined ? i : (i - v + 3) % 3), over = S.phase === 'over', order = [0, 1, 2].map(k => (v + k) % 3);
      const keys = o => Object.fromEntries(Object.entries(o).map(([k, x]) => [at(+k), x]));
      const hide = a => a.map(() => null);
      const R = S.result;
      return {
        rules: S.rules, round: S.round, pot: S.pot, streak: { p: at(S.streak.p), n: S.streak.n }, dealer: at(S.dealer), turn: at(S.turn), phase: S.phase, firstTurn: S.firstTurn, moves: S.moves,
        players: order.map((i, k) => { const P = S.players[i]; return { name: k || blind ? P.name : 'You', chips: P.chips, blocked: P.blocked, wins: P.wins, seat: k, hand: (k || blind) && !over ? hide(P.hand) : P.hand.slice() }; }),
        melds: S.melds.map(m => ({ owner: at(m.owner), cards: m.cards.slice(), type: m.type, ...(m.aces ? { aces: m.aces.slice() } : {}) })),
        stock: hide(S.stock), lastStockDrawer: at(S.lastStockDrawer), discard: S.discard.map((c, i) => (i >= S.discard.length - 2 ? c : null)),
        fight: S.fight && { caller: at(S.fight.caller), responses: keys(S.fight.responses), pending: S.fight.pending.map(at).sort((a, b) => a - b) },
        result: R && Object.assign({}, R, { winner: at(R.winner), ...(R.last === undefined ? {} : { last: at(R.last) }), pays: keys(R.pays), deadwood: order.map(i => R.deadwood[i]), hands: order.map(i => R.hands[i]) }, R.responses ? { caller: at(R.caller), responses: keys(R.responses) } : {}),
        log: S.log.slice(-30)
      };
    }
    viewPusoy(v, blind) {
      const S = this.d.S, n = this.n, at = i => (i - v + n) % n, order = this.all.map(k => (v + k) % n), over = S.phase === 'over', R = S.result;
      return {
        game: 'pusoy', phase: S.phase, round: S.round, moves: S.moves, pay: S.pay, turn: at(S.turn), passes: S.passes, must: S.must, used: S.used.map(c => c.slice()), last: S.last && { ...S.last, by: at(S.last.by) },
        players: order.map((i, k) => { const q = S.players[i]; return { name: k || blind ? q.name : 'You', chips: q.chips, pass: q.pass, wins: q.wins, hand: (k || blind) && !over ? q.hand.map(() => null) : q.hand.slice() }; }),
        result: R && { ...R, winner: at(R.winner), pays: order.map(i => R.pays[i]) }, log: S.log.slice(-30)
      };
    }
    // Pusoy: only my own cards. Of the others only who is ready, and luck once it has shown itself. All cards when the round is over
    viewRows(v, blind) {
      const S = this.d.S, n = this.n, at = i => (i - v + n) % n, order = this.all.map(k => (v + k) % n), over = S.phase === 'over', R = S.result, turn = a => order.map(i => a[i]);
      return {
        game: 'rows', phase: S.phase, round: S.round, moves: S.moves, mode: S.mode, bet: S.bet, bank: at(S.bank), pot: S.pot, split: W.cleanSplit(S.split), luck: !!S.luck,
        players: order.map((i, k) => { const q = S.players[i], mine = !k && !blind || over; return { name: k || blind ? q.name : 'You', chips: q.chips, wins: q.wins, ready: q.ready, luck: q.luck, hand: mine ? q.hand.slice() : q.hand.map(() => null), rows: mine && q.rows ? q.rows.map(r => r.slice()) : null }; }),
        result: R && { fast: R.fast, pot: R.pot, take: R.take, win: R.win < 0 ? -1 : at(R.win), mark: turn(R.mark), foul: turn(R.foul || []), part: turn(R.part || []), pts: turn(R.pts), got: turn(R.got), dbl: turn(R.dbl) }, log: S.log.slice(-30)
      };
    }
    // Color Game: there is nothing secret. Chips show as soon as someone is ready, and the dice don't exist before the bangka rolls
    viewColor(v, blind) {
      const S = this.d.S, n = this.n, at = i => (i - v + n) % n, order = this.all.map(k => (v + k) % n), R = S.result;
      return {
        game: 'color', phase: S.phase, round: S.round, moves: S.moves, max: S.max, limit: S.limit, bank: at(S.bank),
        players: order.map((i, k) => { const q = S.players[i]; return { name: k || blind ? q.name : 'You', chips: q.chips, wins: q.wins, ready: q.ready, bets: q.bets.slice() }; }),
        result: R && { res: R.res.slice(), m: R.m.slice(), got: order.map(i => R.got[i]), jun: 0 }, log: S.log.slice(-30)
      };
    }
    // Bingo: my own cards and the numbers that are out. Never the numbers that still come, and of the others only how many they have to go
    viewBingo(v, blind) {
      const S = this.d.S, n = this.n, at = i => (i - v + n) % n, order = this.all.map(k => (v + k) % n), R = S.result, play = S.phase !== 'buy';
      return {
        game: 'bingo', phase: S.phase, round: S.round, moves: S.moves, price: S.price, rule: S.rule, pat: S.pat, pot: R ? R.pot : S.kitty, out: S.out.slice(), claims: S.claims.map(at),
        players: order.map((i, k) => { const q = S.players[i], mine = !k && !blind; return { name: k || blind ? q.name : 'You', chips: q.chips, wins: q.wins, ready: q.ready, count: q.cards.length, to: play && !mine ? q.to : null, paid: mine ? q.paid : 0, cards: mine ? q.cards.map(c => c.slice()) : [] }; }),
        result: R && { ...(R.none ? { none: true } : {}), pot: R.pot, share: R.share, count: R.count, got: order.map(i => R.got[i]), wins: R.wins.map(w => ({ i: at(w.i), card: w.card.slice(), line: w.line.slice() })) }, log: S.log.slice(-30)
      };
    }
    // Unggoy: my own cards. Of the others how many, and which place is pushed up. The card someone took is only for the two of them, unless it was a pair.
    // The hidden card stays hidden until the end. first: the cards I was dealt, until someone takes the first card
    viewUnggoy(v, blind) {
      const S = this.d.S, n = this.n, at = i => (i < 0 ? -1 : (i - v + n) % n), order = this.all.map(k => (v + k) % n), over = S.phase === 'over', R = S.result, L = S.last, sees = L && (L.pair || !blind && (L.by === v || L.from === v));
      return {
        game: 'unggoy', phase: S.phase, round: S.round, moves: S.moves, each: S.each, turn: at(S.turn), ape: at(S.ape), hid: over ? S.hid : null, pile: S.pile.map(x => ({ by: at(x.by), cards: x.cards.slice() })),
        players: order.map((i, k) => { const q = S.players[i], mine = !k && !blind; return { name: k || blind ? q.name : 'You', chips: q.chips, wins: q.wins, up: q.up, place: q.place, hand: mine || over ? q.hand.slice() : q.hand.map(() => null), first: mine && !S.moves ? q.first.slice() : [] }; }),
        last: L && { by: at(L.by), from: at(L.from), at: L.at, card: sees ? L.card : null, pair: L.pair && L.pair.slice() },
        result: R && { ape: at(R.ape), card: R.card, hid: R.hid, each: R.each, got: order.map(i => R.got[i]) }, log: S.log.slice(-30)
      };
    }
    // Lucky 9: my own cards. Of the others how many, and whether they have decided. Never the cards that still come. All cards when the round is over
    viewLucky(v, blind) {
      const S = this.d.S, n = this.n, at = i => (i < 0 ? -1 : (i - v + n) % n), order = this.all.map(k => (v + k) % n), over = S.phase === 'over', R = S.result;
      return {
        game: 'lucky', phase: S.phase, round: S.round, moves: S.moves, mode: S.mode, bet: S.bet, bank: at(S.bank),
        players: order.map((i, k) => { const q = S.players[i], mine = !k && !blind; return { name: k || blind ? q.name : 'You', chips: q.chips, wins: q.wins, hit: q.hit, done: q.done, hand: mine || over ? q.hand.slice() : q.hand.map(() => null) }; }),
        result: R && { pts: order.map(i => R.pts[i]), nine: order.map(i => R.nine[i]), got: order.map(i => R.got[i]), won: R.won.map(at) }, log: S.log.slice(-30)
      };
    }
    roomFor(v) {
      const d = this.d, n = this.n, at = i => (i - v + n) % n, mine = this.person(v) === d.seats[v], slow = mine ? this.slowOnes(v) : [];
      return { viewers: this.viewers.map(w => w.name), slow: slow.length ? { who: at(slow[0]), left: this.slowAt() - this.h.now() } : null, code: d.code, base: d.base, ante: d.ante, rules: this.rules(), min: this.min(), floor: this.game.floor(this.rules()), game: d.game || 'tongits', n, open: !!d.open, ...(d.meet ? { meet: true } : {}), ...(d.local ? { local: true, hostOff: d.seats[d.host] && !d.seats[d.host].on ? this.h.now() - d.seats[d.host].since : 0, ...(v === d.host ? { knocks: this.viewers.filter(w => w.ask).map(w => ({ id: w.id, name: w.name })), missed: (d.missed || []).map(x => ({ name: x.name, at: x.at, ago: this.h.now() - x.at })) } : {}) } : {}), host: at(d.host), boss: this.isHost(v), playing: !!d.S, ready: d.ready.map(at), idle: !!(d.seats[v] && d.seats[v].idle), wait: !!d.S && this.person(v) !== d.seats[v], counts: d.counts, clock: d.S && (this.timed || ['over', 'call', 'last'].includes(d.S.phase)) ? { left: Math.max(0, d.ends - this.h.now()), total: d.S.phase === 'over' ? Math.max(NEXT, Math.min(NEXT + BORROW, d.ends - d.movedAt - (d.show || 950))) : d.S.phase === 'fight' ? FIGHT : this.turnMs } : null, seats: this.all.map(k => { const i = (v + k) % n, s = d.seats[i]; return s && { kind: s.kind, name: s.name, on: s.on && !s.idle, left: !!s.left, coins: s.kind === 'human' ? s.coins : null, owes: s.kind === 'human' && s.debt > 0, next: s.next ? s.next.name : null, seat: i }; }).map((s, k) => s || { kind: null, seat: (v + k) % n }) };
    }
    sync(ev) {
      const d = this.d; if (!d) return;
      const evFor = v => { const at = i => (i - v + this.n) % this.n; return !ev ? null : ev.start ? { start: true, broke: ev.broke.map(at), add: ev.add, news: ev.news } : ev.p === undefined ? ev : { p: at(ev.p), a: ev.a }; };
      d.seats.forEach((s, v) => {
        const p = this.person(v); if (!p || !p.on) return;
        if (d.S && p !== s) return this.h.send(v, p.eyes ? { t: 'sync', room: this.roomFor(v), s: this.view(v, true), ev: evFor(v) } : { t: 'sync', room: this.roomFor(v), s: null, ev: null });
        this.h.send(v, { t: 'sync', room: this.roomFor(v), s: this.view(v), ev: evFor(v) });
      });
      if (this.viewers.length) { const m = { t: 'sync', room: { ...this.roomFor(0), knocks: undefined, missed: undefined, viewer: true, wait: true, boss: false, idle: false, free: this.freeSeat(), slow: null }, s: this.view(0, true), ev: evFor(0) }; this.viewers.forEach(w => this.h.send(w.id, w.ask ? { ...m, room: { ...m.room, knock: true } } : m)); }
      this.announce(); this.plan();
    }
  }
  return { Room, CODE, cleanName, cleanSay, startChips };
})(TongitsEngine, PusoyEngine, RowsEngine, ColorEngine, BingoEngine, UnggoyEngine, LuckyEngine);
// Sends notifications to phones (Web Push), with nothing but the standard crypto of the server.
// The key pair is made once by the bank and never leaves it. Messages are encrypted for the one phone they go to (RFC 8291, RFC 8292).
const pushHost = u => { try { const x = new URL(u); return x.protocol === 'https:' && !x.port && !x.username && /(^|\.)(push\.apple\.com|fcm\.googleapis\.com|push\.services\.mozilla\.com|notify\.windows\.com)$/.test(x.hostname) ? x : null; } catch (e) { return null; } }; // only the real push services
const b64 = b => btoa(String.fromCharCode(...new Uint8Array(b))).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
const unb64 = s => Uint8Array.from(atob(String(s).replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0));
const joinBytes = (...a) => { const o = new Uint8Array(a.reduce((n, x) => n + x.length, 0)); let i = 0; for (const x of a) { o.set(x, i); i += x.length; } return o; };
const utf = s => new TextEncoder().encode(s);
async function newPushKeys() {
  const k = await crypto.subtle.generateKey({ name: 'ECDSA', namedCurve: 'P-256' }, true, ['sign', 'verify']);
  return { pub: b64(await crypto.subtle.exportKey('raw', k.publicKey)), jwk: await crypto.subtle.exportKey('jwk', k.privateKey) };
}
async function hkdf(salt, ikm, info, n) { return new Uint8Array(await crypto.subtle.deriveBits({ name: 'HKDF', hash: 'SHA-256', salt, info }, await crypto.subtle.importKey('raw', ikm, 'HKDF', false, ['deriveBits']), n * 8)); }
async function encryptPush(sub, text) {
  const ua = unb64(sub.p256dh), auth = unb64(sub.auth), me = await crypto.subtle.generateKey({ name: 'ECDH', namedCurve: 'P-256' }, true, ['deriveBits']);
  const pub = new Uint8Array(await crypto.subtle.exportKey('raw', me.publicKey)), theirs = await crypto.subtle.importKey('raw', ua, { name: 'ECDH', namedCurve: 'P-256' }, false, []);
  const shared = new Uint8Array(await crypto.subtle.deriveBits({ name: 'ECDH', public: theirs }, me.privateKey, 256)), salt = crypto.getRandomValues(new Uint8Array(16));
  const ikm = await hkdf(auth, shared, joinBytes(utf('WebPush: info\0'), ua, pub), 32);
  const key = await crypto.subtle.importKey('raw', await hkdf(salt, ikm, utf('Content-Encoding: aes128gcm\0'), 16), 'AES-GCM', false, ['encrypt']);
  const body = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv: await hkdf(salt, ikm, utf('Content-Encoding: nonce\0'), 12) }, key, joinBytes(utf(text), new Uint8Array([2]))));
  return joinBytes(salt, new Uint8Array([0, 0, 16, 0, pub.length]), pub, body);
}
async function pushToken(keys, origin, now) {
  const t = b64(utf(JSON.stringify({ typ: 'JWT', alg: 'ES256' }))) + '.' + b64(utf(JSON.stringify({ aud: origin, exp: Math.floor(now / 1000) + 12 * 3600, sub: 'https://huntzdk.github.io/TongItsGame/' })));
  const k = await crypto.subtle.importKey('jwk', keys.jwk, { name: 'ECDSA', namedCurve: 'P-256' }, false, ['sign']);
  return t + '.' + b64(await crypto.subtle.sign({ name: 'ECDSA', hash: 'SHA-256' }, k, utf(t)));
}
// 'ok', 'gone' (that phone has turned it off) or 'no'
async function sendPush(keys, sub, message) {
  const u = pushHost(sub.endpoint); if (!u) return 'gone';
  try {
    const r = await fetch(sub.endpoint, { method: 'POST', redirect: 'manual', signal: AbortSignal.timeout(6000), body: await encryptPush(sub, JSON.stringify(message)), headers: { authorization: `vapid t=${await pushToken(keys, u.origin, Date.now())}, k=${keys.pub}`, 'content-encoding': 'aes128gcm', 'content-type': 'application/octet-stream', ttl: '900', urgency: 'high' } });
    return r.ok ? 'ok' : r.status === 404 || r.status === 410 ? 'gone' : 'no';
  } catch (e) { return 'no'; }
}
// The bank: everyone's coins, the daily gift and the leaderboard. One Durable Object with a small SQL database.
// Phones can only ask for their wallet, the gift, the leaderboard, a loan from Mang Jun and paying it back. Only rooms can pay.
// Mang Jun lends 1,000 coins now for 1,200 back. The debt never grows, and 20% of every win goes to it.
const BANK = { LOAN: 1000, BACK: 1200, LOANS: 5, CUT: 0.2, START: 1000, GIFT: 500, DAY: 864e5, TOP: 50 };
const bankDay = now => Math.floor(now / BANK.DAY);            // a new gift every day at 00:00 UTC
const bankWeek = now => Math.floor((bankDay(now) + 3) / 7);   // weeks start on Monday, 00:00 UTC
// Two names that look the same count as one: Ana, ana and A.n.a
const nameTag = n => { const s = String(n || '').normalize('NFKC').toLowerCase(); return s.replace(/[\s._\-'’*]+/g, '') || s; };
const gameTitle = g => ({ pusoy: 'Pusoy Dos', rows: 'Pusoy', color: 'Color Game', bingo: 'Bingo', unggoy: 'Unggoy', lucky: 'Lucky 9' }[g] || 'Tong-its');
class TongitsBank {
  constructor(ctx, env) {
    this.ctx = ctx; this.env = env; this.sql = ctx.storage.sql;
    this.sql.exec(`CREATE TABLE IF NOT EXISTS players (id TEXT PRIMARY KEY, name TEXT NOT NULL DEFAULT '', coins INTEGER NOT NULL, won INTEGER NOT NULL DEFAULT 0, week INTEGER NOT NULL DEFAULT 0, week_won INTEGER NOT NULL DEFAULT 0, rounds INTEGER NOT NULL DEFAULT 0, gift INTEGER NOT NULL DEFAULT 0, room TEXT NOT NULL DEFAULT '', seen INTEGER NOT NULL);
      CREATE INDEX IF NOT EXISTS by_week ON players (week, week_won DESC); CREATE INDEX IF NOT EXISTS by_won ON players (won DESC);
      CREATE TABLE IF NOT EXISTS paid (tx TEXT PRIMARY KEY, at INTEGER NOT NULL);`);
    // v2.3: added to the wallets that already exist. debt: what they owe Mang Jun. good: paid everything back
    const has = this.sql.exec('PRAGMA table_info(players)').toArray().map(c => c.name);
    for (const c of ['debt', 'good']) if (!has.includes(c)) this.sql.exec(`ALTER TABLE players ADD COLUMN ${c} INTEGER NOT NULL DEFAULT 0`);
    // v2.4: public tables, friends and phones that want notifications
    this.sql.exec(`CREATE TABLE IF NOT EXISTS tables (code TEXT PRIMARY KEY, data TEXT NOT NULL, free INTEGER NOT NULL, at INTEGER NOT NULL);
      CREATE TABLE IF NOT EXISTS pals (a TEXT NOT NULL, b TEXT NOT NULL, ref TEXT NOT NULL, at INTEGER NOT NULL, off INTEGER NOT NULL DEFAULT 0, asked INTEGER NOT NULL DEFAULT 0, PRIMARY KEY (a, b));
      CREATE TABLE IF NOT EXISTS phones (endpoint TEXT PRIMARY KEY, id TEXT NOT NULL, p256dh TEXT NOT NULL, auth TEXT NOT NULL, at INTEGER NOT NULL); CREATE INDEX IF NOT EXISTS by_phone ON phones (id);
      CREATE TABLE IF NOT EXISTS keep (k TEXT PRIMARY KEY, v TEXT NOT NULL);`);
    this.sql.exec('CREATE INDEX IF NOT EXISTS by_debt ON players (debt DESC)');
    // v3.2: one player for each name. tag: the name without capitals and spaces, of the one player who owns it. hid: replaced by another wallet
    if (!has.includes('tag')) this.ctx.storage.transactionSync(() => {
      this.sql.exec("ALTER TABLE players ADD COLUMN tag TEXT NOT NULL DEFAULT ''"); this.sql.exec('ALTER TABLE players ADD COLUMN hid INTEGER NOT NULL DEFAULT 0');
      this.sql.exec('CREATE INDEX IF NOT EXISTS by_tag ON players (tag)');
      for (const p of this.sql.exec("SELECT id, name FROM players WHERE name != '' ORDER BY rounds DESC, seen DESC").toArray()) this.setName(p.id, this.freeName(p.name)); // most rounds first: that one keeps the name
    });
    this.meetTables(has); // v3.4, in meet.js
    if (ctx.setWebSocketAutoResponse) ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair('ping', 'pong')); // the open lines sleep
  }
  one(q, ...a) { return this.sql.exec(q, ...a).toArray()[0]; }
  owner(name) { return this.one('SELECT * FROM players WHERE tag = ? LIMIT 1', nameTag(name)); }
  setName(id, name) { this.sql.exec('UPDATE players SET name = ?, tag = ? WHERE id = ?', name, nameTag(name), id); }
  freeName(name) { let n = name, k = 2; while (this.owner(n)) n = name.slice(0, 11 - String(k).length).trim() + ' ' + k++; return n; }
  // May this player have that name? A name nobody ever finished a round with is free again after a day
  claim(p, name) {
    if (this.one('SELECT 1 AS x FROM banned WHERE tag = ?', nameTag(name))) return false; // the admin took this name away
    const o = this.owner(name); if (o && o.id !== p.id) { if (o.rounds || o.seen > Date.now() - BANK.DAY) return false; this.sql.exec("UPDATE players SET name = '', tag = '' WHERE id = ?", o.id); }
    this.setName(p.id, name); return true;
  }
  // name: what the phone calls itself. A name of someone else is not taken over: the player keeps the old one, or gets a number
  player(id, name) {
    const now = Date.now(); let p = this.one('SELECT * FROM players WHERE id = ?', id);
    if (!p) { this.sql.exec('INSERT INTO players (id, coins, seen) VALUES (?, ?, ?)', id, BANK.START, now); this.count('fresh'); p = { ...this.one('SELECT * FROM players WHERE id = ?', id), fresh: true }; }
    if (name && (name !== p.name || !p.tag)) { this.sql.exec('UPDATE players SET seen = ? WHERE id = ?', now, id); if (!this.claim(p, name) && !p.tag) this.setName(id, this.freeName(this.one('SELECT 1 AS x FROM banned WHERE tag = ?', nameTag(name)) ? 'Player' : name)); p = { ...this.one('SELECT * FROM players WHERE id = ?', id), fresh: p.fresh }; }
    return p;
  }
  pushKeys() { // made once, then kept
    return this.keys ??= (async () => { const r = this.one("SELECT v FROM keep WHERE k = 'push'"); if (r) return JSON.parse(r.v); const k = await newPushKeys(); this.sql.exec("INSERT OR IGNORE INTO keep (k, v) VALUES ('push', ?)", JSON.stringify(k)); return JSON.parse(this.one("SELECT v FROM keep WHERE k = 'push'").v); })();
  }
  // Friends: everyone I finished a round with. ref is a random name for that person, so real player IDs never reach a phone
  friends(id) {
    const now = Date.now();
    return this.sql.exec(`SELECT p.ref, p.at, p.off, w.name, EXISTS (SELECT 1 FROM phones WHERE id = p.b) AND EXISTS (SELECT 1 FROM pals r WHERE r.a = p.b AND r.b = p.a AND r.off = 0) AS alerts
      FROM pals p JOIN players w ON w.id = p.b WHERE p.a = ? ORDER BY p.off, p.at DESC LIMIT 100`, id).toArray().map(x => ({ id: x.ref, name: x.name || 'Player', ago: now - x.at, alerts: !!x.alerts, off: !!x.off }));
  }
  async invite(id, m) {
    const now = Date.now(), me = this.player(id), p = this.one('SELECT * FROM pals WHERE a = ? AND ref = ?', id, String(m.ref || ''));
    if (!p || p.off || !/^[A-HJ-NP-Z2-9]{5}$/.test(m.code || '') || me.room !== m.code) return { sent: false }; // only to the room I'm in
    if (!this.one('SELECT 1 AS x FROM pals WHERE a = ? AND b = ? AND off = 0', p.b, id)) return { sent: false }; // they removed me
    if (now - p.asked < 60e3) return { sent: true, again: true };
    this.sql.exec('UPDATE pals SET asked = ? WHERE a = ? AND b = ?', now, id, p.b);
    const keys = await this.pushKeys(), list = this.sql.exec('SELECT * FROM phones WHERE id = ? ORDER BY at DESC LIMIT 5', p.b).toArray(); let sent = false;
    for (const [s, r] of await Promise.all(list.map(async s => [s, await sendPush(keys, s, { from: me.name || 'A friend', code: m.code, game: gameTitle(m.game) })]))) { if (r === 'ok') sent = true; if (r === 'gone') this.sql.exec('DELETE FROM phones WHERE endpoint = ?', s.endpoint); }
    if (!sent) this.sql.exec('UPDATE pals SET asked = 0 WHERE a = ? AND b = ?', id, p.b);
    return { sent };
  }
  // From a local room: a friend came while the creator was away, or the creator is back. An open game shows it itself, otherwise it is a notification
  async bell(id, m) {
    const L = this.lines().get(id), t = JSON.stringify({ t: 'bell', kind: m.kind, from: m.from, code: m.code, game: m.game }); if (m.kind === 'back') { if (L) { L.forEach(w => { try { w.send(t); } catch (e) {} }); return {}; } this.sql.exec('INSERT OR REPLACE INTO bells (id, data, at) VALUES (?, ?, ?)', id, t, Date.now()); } // no open game: it waits for the next time, at most an hour
    const keys = await this.pushKeys(); for (const s of this.sql.exec('SELECT * FROM phones WHERE id = ? ORDER BY at DESC LIMIT 5', id).toArray()) if (await sendPush(keys, s, { from: m.from || 'A friend', code: m.code, kind: m.kind, game: gameTitle(m.game) }) === 'gone') this.sql.exec('DELETE FROM phones WHERE endpoint = ?', s.endpoint);
    return {};
  }
  loans(p) { return Math.ceil((p.debt || 0) / BANK.BACK); } // loans still open
  // The same request sent twice, for example after a lost connection, counts once
  once(tx) { if (this.one('SELECT 1 AS x FROM paid WHERE tx = ?', tx)) return false; this.sql.exec('INSERT INTO paid (tx, at) VALUES (?, ?)', tx, Date.now()); return true; }
  wallet(p) {
    const now = Date.now();
    return { coins: p.coins, name: p.name, won: p.won, week: p.week === bankWeek(now) ? p.week_won : 0, rounds: p.rounds, debt: p.debt || 0, loans: this.loans(p), good: !!p.good, gift: BANK.GIFT, giftIn: p.gift === bankDay(now) ? (bankDay(now) + 1) * BANK.DAY - now : 0, fresh: !!p.fresh };
  }
  do(what, id, m) {
    const now = Date.now();
    if (what === 'me') { const p = this.player(id, m.name); return { ...this.wallet(p), ...(p.blocked ? { blocked: true } : {}), ...this.news() }; }
    if (what === 'here' || what === 'ask' || what === 'answer' || what === 'practice') return this[what](id, m);
    if (what.startsWith('adm-')) return this.admin(what, m);
    if (what === 'name') { const p = this.player(id), n = m.name; return n && (n === p.name && p.tag || this.claim(p, n)) ? { name: n } : { taken: true }; } // before making or joining a room
    if (what === 'retire') { if (m.to && m.to !== id && this.one('SELECT 1 AS x FROM players WHERE id = ?', id) && this.one('SELECT 1 AS x FROM players WHERE id = ?', m.to)) this.sql.exec("UPDATE players SET hid = 1, tag = '' WHERE id = ?", id); return {}; } // this phone now uses another wallet
    if (what === 'rooms') return this.sql.exec('SELECT data FROM tables WHERE at > ? ORDER BY free = 0, at DESC LIMIT 30', now - 3 * 3600e3).toArray().map(x => JSON.parse(x.data)).filter(t => !t.game || (t.game === 'rows' ? +m.rw >= 2 : t.game === 'color' ? +m.cg >= 1 : t.game === 'bingo' ? +m.bg >= 1 : t.game === 'unggoy' ? +m.ug >= 1 : t.game === 'lucky' ? +m.lk >= 1 : m.pd)); // older phones don't know every game
    if (what === 'list') { // from a public room, when something in it changed
      if (m.table) this.sql.exec('INSERT OR REPLACE INTO tables (code, data, free, at) VALUES (?, ?, ?, ?)', m.room, JSON.stringify({ code: m.room, ...m.table }), (m.table.n || 3) - m.table.people.length, now); else this.sql.exec('DELETE FROM tables WHERE code = ?', m.room);
      this.sql.exec('DELETE FROM tables WHERE at < ?', now - BANK.DAY); this.changed(); return {};
    }
    if (what === 'friends') return this.pushKeys().then(k => ({ list: this.friends(id), key: k.pub }));
    if (what === 'unfriend') { this.sql.exec('UPDATE pals SET off = ? WHERE a = ? AND ref = ?', m.back ? 0 : 1, id, String(m.ref || '')); return {}; }
    if (what === 'invite') return this.invite(id, m); if (what === 'bell') return this.bell(id, m);
    if (what === 'alerts') { // this phone wants notifications, or not any more
      if (m.off) { this.sql.exec('DELETE FROM phones WHERE endpoint = ? AND id = ?', String(m.off), id); return { on: false }; }
      const s = m.sub || {}, k = s.keys || {}; if (!pushHost(s.endpoint) || !/^[\w-]{80,100}={0,2}$/.test(k.p256dh || '') || !/^[\w-]{20,30}={0,2}$/.test(k.auth || '')) return { on: false };
      this.player(id); this.sql.exec('INSERT OR REPLACE INTO phones (endpoint, id, p256dh, auth, at) VALUES (?, ?, ?, ?, ?)', s.endpoint, id, k.p256dh, k.auth, now); return { on: true };
    }
    if (what === 'known') return { known: !!this.one('SELECT 1 AS x FROM players WHERE id = ?', id) };
    if (what === 'gift') {
      const p = this.player(id), got = p.gift !== bankDay(now);
      if (got) this.sql.exec('UPDATE players SET coins = coins + ?, gift = ?, seen = ? WHERE id = ?', BANK.GIFT, bankDay(now), now, id);
      return { ...this.wallet(this.player(id)), got };
    }
    if (what === 'loan' || what === 'repay') {
      const tx = /^[A-Z0-9]{12,24}$/.test(m.tx || '') ? id + ':' + m.tx : '', n = Math.floor(+m.n); let done = false;
      if (tx && n > 0) this.ctx.storage.transactionSync(() => {
        const p = this.player(id);
        if (what === 'loan') { // only for someone who can't pay for the table, and never more than five open loans
          const need = Math.min(1e6, +m.need || 0);
          if (n > BANK.LOANS || this.loans(p) + n > BANK.LOANS || p.coins + BANK.LOAN * (n - 1) >= need || !this.once(tx)) return;
          this.sql.exec('UPDATE players SET coins = coins + ?, debt = debt + ?, good = 0, seen = ? WHERE id = ?', BANK.LOAN * n, BANK.BACK * n, now, id);
        } else {
          const x = Math.min(n, p.debt, p.coins); if (x <= 0 || !this.once(tx)) return;
          this.sql.exec('UPDATE players SET coins = coins - ?1, debt = debt - ?1, good = CASE WHEN debt = ?1 THEN 1 ELSE good END, seen = ?2 WHERE id = ?3', x, now, id);
        }
        done = true;
      });
      return { ...this.wallet(this.player(id)), done };
    }
    if (what === 'top') {
      const p = this.player(id), w = bankWeek(now), list = q => q.toArray().map(x => ({ name: x.name || 'Player', won: x.n, me: x.id === id, good: !!x.good }));
      const mine = p.week === w ? p.week_won : 0;
      return {
        week: list(this.sql.exec('SELECT id, name, good, week_won AS n FROM players WHERE week = ? AND hid = 0 AND blocked = 0 ORDER BY week_won DESC, seen LIMIT ?', w, BANK.TOP)),
        all: list(this.sql.exec('SELECT id, name, good, won AS n FROM players WHERE rounds > 0 AND hid = 0 AND blocked = 0 ORDER BY won DESC, seen LIMIT ?', BANK.TOP)),
        utang: list(this.sql.exec('SELECT id, name, 0 AS good, debt AS n FROM players WHERE debt > 0 AND hid = 0 AND blocked = 0 ORDER BY debt DESC, seen LIMIT ?', BANK.TOP)),
        me: { week: p.rounds && p.week === w ? { won: mine, rank: this.one('SELECT COUNT(*) AS n FROM players WHERE week = ? AND hid = 0 AND blocked = 0 AND week_won > ?', w, mine).n + 1 } : null, all: p.rounds ? { won: p.won, rank: this.one('SELECT COUNT(*) AS n FROM players WHERE rounds > 0 AND hid = 0 AND blocked = 0 AND won > ?', p.won).n + 1 } : null, utang: p.debt ? { won: p.debt, rank: this.one('SELECT COUNT(*) AS n FROM players WHERE hid = 0 AND blocked = 0 AND debt > ?', p.debt).n + 1 } : null },
        practice: this.practiceTop(id),
        endsIn: ((w + 1) * 7 - 3) * BANK.DAY - now
      };
    }
    if (what === 'sit') { this.sql.exec('UPDATE players SET room = ?, seen = ? WHERE id = ?', m.room, now, id); return {}; }
    if (what === 'pay') { // from a room. The same payment sent twice counts once
      const w = bankWeek(now), cuts = {}, again = !!this.one('SELECT 1 AS x FROM paid WHERE tx = ?', m.tx);
      if (!again) this.ctx.storage.transactionSync(() => {
        this.sql.exec('INSERT INTO paid (tx, at) VALUES (?, ?)', m.tx, now);
        this.sql.exec('DELETE FROM paid WHERE at < ?', now - 7 * BANK.DAY);
        const played = m.list.filter(x => x.round).map(x => x.pid); // now they are friends
        for (const a of played) for (const b of played) if (a !== b) this.sql.exec('INSERT INTO pals (a, b, ref, at) VALUES (?1, ?2, ?3, ?4) ON CONFLICT (a, b) DO UPDATE SET at = ?4', a, b, crypto.randomUUID(), now);
        for (const x of m.list) {
          if (!x.delta && !x.round) continue; // only asks what is in the wallet
          const p = this.player(x.pid), cut = x.round && x.delta > 0 ? Math.min(p.debt, Math.ceil(x.delta * BANK.CUT)) : 0; // Mang Jun's part of a win
          this.sql.exec('UPDATE players SET coins = MAX(0, coins + ?1), won = won + ?1, week_won = CASE WHEN week = ?2 THEN week_won ELSE 0 END + ?1, week = ?2, rounds = rounds + ?3, hid = CASE WHEN ?3 > 0 THEN 0 ELSE hid END, seen = ?4 WHERE id = ?5', x.delta, w, x.round, now, x.pid);
          if (cut) { this.sql.exec('UPDATE players SET coins = coins - ?1, debt = debt - ?1, good = CASE WHEN debt = ?1 THEN 1 ELSE good END WHERE id = ?2', cut, x.pid); cuts[x.pid] = cut; }
        }
        this.note(m.list);
      });
      return { list: m.list.map(x => { const p = this.player(x.pid); return { pid: x.pid, coins: p.coins, debt: p.debt, cut: cuts[x.pid] || 0, gone: p.room !== m.room }; }) };
    }
    return null;
  }
  async fetch(req) { if (req.headers.get('Upgrade') === 'websocket') return this.openLine(); const m = await req.json(); return Response.json(await this.do(m.what, m.id, m)); }
}
const KEY = /^[A-HJ-NP-Z2-9]{16}$/; // the secret on each phone, also shown as the recovery code. The bank only knows its fingerprint
const playerId = async key => [...new Uint8Array(await crypto.subtle.digest('SHA-256', new TextEncoder().encode('tong-its:' + key)))].slice(0, 16).map(b => b.toString(16).padStart(2, '0')).join('');
const askBank = async (env, m) => { const r = await env.BANK.get(env.BANK.idFromName('bank')).fetch('https://bank/', { method: 'POST', body: JSON.stringify(m) }); if (!r.ok) throw new Error('bank ' + r.status); return r.json(); };
// More of the bank (v3.4): who is playing now, invitations between phones, the practice leaderboard, and what the admin screen may do.
// Nothing here can give anyone coins. Players see each other by name and a random ref, never by player ID.
const MEET = { HERE: 100e3, WRITE: 45e3, ASK: 180e3, NO: 600e3, OPEN: 5, ROUND: 40e3, MOST: 2000, JOIN: 2 };
const REST = 'Online play is resting. Try again later.';
const newCode = () => [...crypto.getRandomValues(new Uint32Array(5))].map(x => 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[x % 32]).join('');
const nextDay = () => (bankDay(Date.now()) + 1) * BANK.DAY;
Object.assign(TongitsBank.prototype, {
  meetTables(has) {
    if (!has.includes('blocked')) this.sql.exec('ALTER TABLE players ADD COLUMN blocked INTEGER NOT NULL DEFAULT 0');
    this.sql.exec(`CREATE TABLE IF NOT EXISTS here (id TEXT PRIMARY KEY, ref TEXT NOT NULL, st TEXT NOT NULL, game TEXT NOT NULL, room TEXT NOT NULL, at INTEGER NOT NULL); CREATE INDEX IF NOT EXISTS by_here ON here (at);
      CREATE TABLE IF NOT EXISTS asks (a TEXT NOT NULL, b TEXT NOT NULL, st TEXT NOT NULL, game TEXT NOT NULL, code TEXT NOT NULL, meet INTEGER NOT NULL, at INTEGER NOT NULL, PRIMARY KEY (a, b));
      CREATE TABLE IF NOT EXISTS practice (id TEXT PRIMARY KEY, won INTEGER NOT NULL, week INTEGER NOT NULL, week_won INTEGER NOT NULL, rounds INTEGER NOT NULL, at INTEGER NOT NULL);
      CREATE TABLE IF NOT EXISTS days (day INTEGER PRIMARY KEY, rounds INTEGER NOT NULL DEFAULT 0, practice INTEGER NOT NULL DEFAULT 0, fresh INTEGER NOT NULL DEFAULT 0);
      CREATE TABLE IF NOT EXISTS flow (a TEXT NOT NULL, b TEXT NOT NULL, n INTEGER NOT NULL, at INTEGER NOT NULL, PRIMARY KEY (a, b));
      CREATE TABLE IF NOT EXISTS bells (id TEXT PRIMARY KEY, data TEXT NOT NULL, at INTEGER NOT NULL);
      CREATE TABLE IF NOT EXISTS banned (tag TEXT PRIMARY KEY);
      CREATE TABLE IF NOT EXISTS tries (ip TEXT PRIMARY KEY, n INTEGER NOT NULL, at INTEGER NOT NULL);
      CREATE TABLE IF NOT EXISTS adminlog (at INTEGER NOT NULL, what TEXT NOT NULL);`);
  },
  count(k, n = 1) { this.sql.exec(`INSERT INTO days (day, ${k}) VALUES (?1, ?2) ON CONFLICT (day) DO UPDATE SET ${k} = ${k} + ?2`, bankDay(Date.now()), n); },
  // ---------- what the owner has switched on ----------
  ops() { if (!this.opsNow) { const r = this.one("SELECT v FROM keep WHERE k = 'ops'"); this.opsNow = { pause: false, warn: true, save: true, warnTo: '', msg: '', until: 0, warned: 0, full: 0, ...(r ? JSON.parse(r.v) : {}) }; } return this.opsNow; },
  setOps(x) { this.opsNow = { ...this.ops(), ...x }; this.sql.exec("INSERT OR REPLACE INTO keep (k, v) VALUES ('ops', ?)", JSON.stringify(this.opsNow)); this.changed(); },
  shut() { const o = this.ops(), day = bankDay(Date.now()); return o.pause ? { paused: true } : o.full === day ? { at: nextDay(), full: true } : null; }, // no new rooms
  news() { const o = this.ops(); return { ...(this.shut() ? { rest: this.shut() } : {}), ...(o.msg && o.until > Date.now() ? { msg: o.msg } : {}) }; },
  // ---------- who is playing now ----------
  // Phones with the game on the screen keep a line open (v3.5), so an invitation arrives at once. Older versions, or a phone whose line fails, ask every half minute
  lines() { // player ID: line. A line that has been silent for a minute is dead
    const L = new Map(); if (!this.ctx.getWebSockets) return L;
    for (const w of this.ctx.getWebSockets()) { const a = w.deserializeAttachment() || {}, t = this.ctx.getWebSocketAutoResponseTimestamp(w); if (a.id && Date.now() - Math.max(t ? +t : 0, a.at) < 70e3) L.set(a.id, [...(L.get(a.id) || []), w]); }
    return L;
  },
  everyone() { // everybody who is here now. Kept for a moment, so many phones cost one look in the database
    const now = Date.now(); if (this.allNow && now - this.allNow.at < 2500) return this.allNow.list; const on = this.lines();
    const list = this.sql.exec(`SELECT h.id, h.st, h.game, h.room, h.ref, h.at, p.name, p.hid, p.blocked, t.data, t.free FROM here h JOIN players p ON p.id = h.id LEFT JOIN tables t ON t.code = h.room AND h.st = 'room' AND t.at > ? WHERE h.at > ?`, now - 3 * 3600e3, now - BANK.DAY).toArray().filter(x => on.has(x.id) || x.at > now - MEET.HERE);
    this.allNow = { at: now, list }; return list;
  },
  near(id, one) {
    const F = new Map(this.sql.exec('SELECT f.b, f.ref, f.off, r.off AS roff FROM pals f LEFT JOIN pals r ON r.a = f.b AND r.b = f.a WHERE f.a = ?', id).toArray().map(x => [x.b, x])), order = { solo: 0, room: 0, home: 1 };
    const L = this.everyone().filter(x => { const f = F.get(x.id); return x.id !== id && !x.hid && !x.blocked && x.name && !(f && (f.off || f.roff)) && (!one || (f ? f.ref : x.ref) === one || x.ref === one); });
    return L.map(x => { const f = F.get(x.id); return { id: x.id, st: x.st, room: x.room, ref: f ? f.ref : x.ref, name: x.name, friend: !!f, game: x.game, at: x.at, how: x.st !== 'room' ? x.st : !x.data ? 'private' : x.free > 0 ? 'free' : 'full', ...(x.data ? { code: x.room } : {}) }; })
      .sort((a, b) => b.friend - a.friend || order[a.st] - order[b.st] || b.at - a.at).slice(0, 30);
  },
  shown(x) { return { ref: x.ref, name: x.name, friend: x.friend, game: x.game, how: x.how, ...(x.code ? { code: x.code } : {}) }; },
  here(id, m) {
    const now = Date.now(), old = this.one('SELECT * FROM here WHERE id = ?', id);
    if (m.st === 'off') { if (old && old.at) { this.sql.exec('UPDATE here SET at = 0 WHERE id = ?', id); this.changed(); } return {}; }
    const p = this.player(id, m.name), code = String(m.code || ''), room = m.st === 'room' && p.room === code ? code : '', st = m.st === 'room' ? (room ? 'room' : 'home') : m.st === 'solo' ? 'solo' : 'home', game = ['pusoy', 'rows', 'color', 'bingo', 'unggoy', 'lucky'].includes(m.game) ? m.game : 'tongits', other = !old || old.st !== st || old.game !== game || old.room !== room || !old.at || m.was !== undefined && p.name !== m.was;
    if (!old || old.st !== st || old.game !== game || old.room !== room || now - old.at > MEET.WRITE) { this.sql.exec('INSERT INTO here (id, ref, st, game, room, at) VALUES (?1, ?2, ?3, ?4, ?5, ?6) ON CONFLICT (id) DO UPDATE SET st = ?3, game = ?4, room = ?5, at = ?6', id, old ? old.ref : crypto.randomUUID(), st, game, room, now); this.allNow = null; }
    if (!old) { this.sql.exec('DELETE FROM here WHERE at < ?', now - 2 * BANK.DAY); this.sql.exec('DELETE FROM asks WHERE at < ?', now - BANK.DAY); }
    if (other) this.changed(); return this.state(id);
  },
  // What one phone gets to see
  state(id) {
    const now = Date.now(), p = this.one('SELECT blocked FROM players WHERE id = ?', id) || {}, h = this.one('SELECT st, room FROM here WHERE id = ?', id) || {}; if (p.blocked) return { near: [], asks: [], ans: [], ...this.news() };
    const L = this.near(id), who = x => L.find(y => y.id === x) || this.near(id, this.refOf(id, x))[0];
    const asks = this.shut() ? [] : this.sql.exec("SELECT * FROM asks WHERE b = ? AND st = 'ask' AND at > ?", id, now - MEET.ASK).toArray().filter(x => (x.meet === MEET.JOIN ? h.st === 'room' && h.room === x.code : h.st !== 'room')).map(x => { const w = who(x.a); return w && { n: x.at, ref: w.ref, name: w.name, game: x.game, ...(x.meet === MEET.JOIN ? { join: true } : {}) }; }).filter(Boolean);
    const ans = this.sql.exec("SELECT s.*, p.name FROM asks s JOIN players p ON p.id = s.b WHERE s.a = ? AND s.st != 'ask' AND s.at > ?", id, now - 60e3).toArray().map(x => ({ n: x.at, ref: this.refOf(id, x.b), name: x.name, yes: x.st === 'yes', game: x.game, ...(x.meet === MEET.JOIN ? { join: true } : {}), ...(x.st === 'yes' ? { code: x.code, meet: x.meet === 1 } : {}) }));
    return { near: L.map(x => this.shown(x)), asks, ans, ...this.news() };
  },
  refOf(id, other) { const f = this.one('SELECT ref FROM pals WHERE a = ? AND b = ?', id, other) || this.one('SELECT ref FROM here WHERE id = ?', other); return f ? f.ref : ''; },
  tell(id) { const W = this.lines().get(id); if (W) { const t = JSON.stringify({ t: 'here', ...this.state(id) }); W.forEach(w => { try { w.send(t); } catch (e) {} }); } },
  // Someone came, went or changed tables: everybody gets a new list, at most once every two seconds, and less often when it is busy
  changed() {
    this.allNow = null; if (this.telling || !this.ctx.getWebSockets) return; const n = this.ctx.getWebSockets().length; if (!n) return;
    this.telling = setTimeout(() => { this.telling = 0; try { for (const id of this.lines().keys()) this.tell(id); } catch (e) {} }, n > 60 ? 30e3 : n > 20 ? 8e3 : 2e3);
  },
  // Ana invites Ben. room: she already sits in a room. Without it, both move to a new one. join: she asks to come into the private room where her friend is
  ask(id, m) {
    const now = Date.now(), me = this.player(id), t = this.near(id, String(m.ref || ''))[0]; if (me.blocked || this.shut()) return { rest: this.shut() || { paused: true } };
    const join = m.join === true; if (!t || (join ? t.how !== 'private' || !t.friend : t.st === 'room')) return { gone: true };
    if (!me.name) return { noname: true };
    const back = !join && this.one("SELECT * FROM asks WHERE a = ? AND b = ? AND st = 'ask' AND meet != ? AND at > ?", t.id, id, MEET.JOIN, now - MEET.ASK); if (back) return this.answer(id, { ref: m.ref, yes: true }); // they asked each other
    const old = this.one('SELECT * FROM asks WHERE a = ? AND b = ?', id, t.id); if (old && old.st === 'no' && now - old.at < MEET.NO) return { busy: true }; if (old && old.st === 'ask' && now - old.at < 60e3) return { sent: true };
    if (this.one("SELECT COUNT(*) AS n FROM asks WHERE a = ? AND st = 'ask' AND at > ?", id, now - 120e3).n >= MEET.OPEN) return { slow: true };
    const code = join ? t.room : /^[A-HJ-NP-Z2-9]{5}$/.test(m.room || '') && me.room === m.room ? m.room : ''; // the code of a private room only goes out after a yes
    this.sql.exec("INSERT OR REPLACE INTO asks (a, b, st, game, code, meet, at) VALUES (?, ?, 'ask', ?, ?, ?, ?)", id, t.id, ['pusoy', 'rows', 'color', 'bingo', 'unggoy', 'lucky'].includes(join ? t.game : m.game) ? (join ? t.game : m.game) : 'tongits', code, join ? MEET.JOIN : code ? 0 : 1, now);
    this.tell(t.id); return { sent: true };
  },
  answer(id, m) {
    const now = Date.now(), t = this.near(id, String(m.ref || ''))[0], x = t && this.one("SELECT * FROM asks WHERE a = ? AND b = ? AND st = 'ask' AND at > ?", t.id, id, now - MEET.ASK);
    if (!x) return { gone: true };
    if (!m.yes) { this.sql.exec("UPDATE asks SET st = 'no', at = ? WHERE a = ? AND b = ?", now, t.id, id); this.tell(t.id); return {}; }
    if (this.shut()) return { rest: this.shut() };
    if (x.meet === MEET.JOIN) { // let in: only to the room where I still am
      const h = this.one('SELECT room FROM here WHERE id = ?', id); if (!h || h.room !== x.code) return { gone: true };
      this.sql.exec("UPDATE asks SET st = 'yes', at = ? WHERE a = ? AND b = ?", now, t.id, id); this.tell(t.id); return { in: true, name: t.name };
    }
    const code = x.code || (t.st === 'room' ? t.room : newCode()), meet = !x.code && t.st !== 'room';
    this.sql.exec("UPDATE asks SET st = 'yes', code = ?, meet = ?, at = ? WHERE a = ? AND b = ?", code, meet ? 1 : 0, now, t.id, id);
    this.tell(t.id); return { yes: true, code, meet, game: x.game, name: t.name };
  },
  // ---------- the open line ----------
  openLine() {
    if (this.ctx.getWebSockets().length > 1500) return new Response('Too many lines', { status: 429 });
    const [client, server] = Object.values(new WebSocketPair()); this.ctx.acceptWebSocket(server); server.serializeAttachment({ id: '', at: Date.now() }); return new Response(null, { status: 101, webSocket: client });
  },
  async webSocketMessage(ws, text) {
    if (typeof text !== 'string' || text.length > 600) return ws.close(4008, 'no'); let m; try { m = JSON.parse(text); } catch (e) { return; } if (!m || typeof m !== 'object') return;
    const a = ws.deserializeAttachment() || {}, s = Math.floor(Date.now() / 1e4), n = a.s === s ? a.n + 1 : 1; if (n > 25) return ws.close(4008, 'Too many messages');
    let id = a.id; if (!id) { if (!KEY.test(m.key || '')) return ws.close(4008, 'key'); id = await playerId(m.key); }
    const name = TongitsRoom.cleanName(m.name); ws.serializeAttachment({ id, at: Date.now(), s, n, name }); this.allNow = null;
    ws.send(JSON.stringify({ t: 'here', ...this.here(id, { st: String(m.st || ''), game: m.game, code: m.code, name, was: a.name }) }));
    if (!a.id) { const b = this.one('SELECT * FROM bells WHERE id = ?', id); if (b) { this.sql.exec('DELETE FROM bells WHERE id = ? OR at < ?', id, Date.now() - BANK.DAY); if (Date.now() - b.at < 3600e3) ws.send(b.data); } }
  },
  lineGone(ws) { const a = ws.deserializeAttachment() || {}; if (!a.id) return; ws.serializeAttachment({ ...a, id: '' }); this.allNow = null; if (!this.lines().has(a.id)) this.here(a.id, { st: 'off' }); },
  async webSocketClose(ws) { this.lineGone(ws); try { ws.close(); } catch (e) {} },
  async webSocketError(ws) { this.lineGone(ws); },
  // ---------- practice coins: rounds against the computer, played on the phone. The server can't check them, only limit how fast they grow ----------
  practice(id, m) {
    const now = Date.now(), d = Math.round(+m.d), n = Math.floor(+m.n), w = bankWeek(now), tx = /^[A-Z0-9]{12,24}$/.test(m.tx || '') ? id + ':' + m.tx : '';
    if (!tx || !(n >= 1 && n <= 100) || !Number.isFinite(d) || Math.abs(d) > MEET.MOST * n) return { no: true };
    const p = this.one('SELECT * FROM practice WHERE id = ?', id); if (p && now - p.at < MEET.ROUND * (n - 1) + 15e3) return { wait: true };
    this.player(id, m.name); if (!this.once(tx)) return { ok: true };
    this.sql.exec('INSERT INTO practice (id, won, week, week_won, rounds, at) VALUES (?1, ?2, ?3, ?2, ?4, ?5) ON CONFLICT (id) DO UPDATE SET won = won + ?2, week_won = CASE WHEN week = ?3 THEN week_won ELSE 0 END + ?2, week = ?3, rounds = rounds + ?4, at = ?5', id, d, w, n, now);
    this.count('practice', n); return { ok: true };
  },
  practiceTop(id) {
    const w = bankWeek(Date.now()), p = this.one('SELECT * FROM practice WHERE id = ?', id), ok = 'p.hid = 0 AND p.blocked = 0';
    const list = q => q.toArray().map(x => ({ name: x.name || 'Player', won: x.n, me: x.id === id })), rank = (n, c, ...a) => this.one(`SELECT COUNT(*) AS n FROM practice s JOIN players p ON p.id = s.id WHERE ${ok} AND ${c}`, ...a, n).n + 1;
    return {
      week: list(this.sql.exec(`SELECT s.id, p.name, s.week_won AS n FROM practice s JOIN players p ON p.id = s.id WHERE s.week = ? AND ${ok} ORDER BY n DESC LIMIT ?`, w, BANK.TOP)),
      all: list(this.sql.exec(`SELECT s.id, p.name, s.won AS n FROM practice s JOIN players p ON p.id = s.id WHERE ${ok} ORDER BY n DESC LIMIT ?`, BANK.TOP)),
      me: { week: p && p.week === w ? { won: p.week_won, rank: rank(p.week_won, 's.week = ? AND s.week_won > ?', w) } : null, all: p ? { won: p.won, rank: rank(p.won, 's.won > ?') } : null }
    };
  },
  // After a round for coins: who lost to whom, so the admin can see someone losing on purpose
  note(list) {
    const now = Date.now(), P = list.filter(x => x.round), top = P.find(x => x.delta > 0); if (!P.length) return; this.count('rounds'); if (!top) return;
    for (const x of P) if (x !== top && x.delta < 0) { this.sql.exec('INSERT INTO flow (a, b, n, at) VALUES (?1, ?2, 1, ?3) ON CONFLICT (a, b) DO UPDATE SET n = CASE WHEN at < ?4 THEN 1 ELSE n + 1 END, at = ?3', x.pid, top.pid, now, now - 7 * BANK.DAY); this.sql.exec('UPDATE flow SET n = 0 WHERE a = ? AND b = ? AND n > 0', top.pid, x.pid); }
  },
  // ---------- the admin screen. The worker has checked the password before it asks anything here ----------
  wrote(what) { this.sql.exec('INSERT INTO adminlog (at, what) VALUES (?, ?)', Date.now(), what); this.sql.exec('DELETE FROM adminlog WHERE at < ?', Date.now() - 60 * BANK.DAY); },
  busyRooms() { const now = Date.now(); return [...new Set([...this.sql.exec("SELECT DISTINCT room FROM players WHERE room != '' AND seen > ? LIMIT 60", now - 3600e3).toArray().map(x => x.room), ...this.sql.exec('SELECT code FROM tables WHERE at > ? LIMIT 60', now - 3 * 3600e3).toArray().map(x => x.code), ...this.everyone().map(x => x.room).filter(Boolean)])].slice(0, 60); },
  // Without Cloudflare's own numbers: a careful guess from the rounds
  guess() { const day = bankDay(Date.now()), D = this.sql.exec('SELECT * FROM days WHERE day > ? ORDER BY day', day - 7).toArray(); return D.map(x => ({ day: x.day, time: x.rounds * 40, msgs: x.rounds * 85 + x.practice * 10, saves: x.rounds * 100 + x.practice * 8 })); },
  async admin(what, m) {
    const now = Date.now(), day = bankDay(now), p = m.id && this.one('SELECT * FROM players WHERE id = ?', String(m.id));
    if (what === 'adm-try') { const t = this.one('SELECT * FROM tries WHERE ip = ?', m.ip), n = t && now - t.at < 900e3 ? t.n : 0; if (n >= 8) return { locked: true }; this.sql.exec('INSERT OR REPLACE INTO tries (ip, n, at) VALUES (?, ?, ?)', m.ip, n + 1, n ? t.at : now); this.sql.exec('DELETE FROM tries WHERE at < ?', now - 900e3); return {}; }
    if (what === 'adm-ok') { this.sql.exec('DELETE FROM tries WHERE ip = ?', m.ip); return {}; }
    if (what === 'adm-today') {
      const d = this.one('SELECT * FROM days WHERE day = ?', day) || { rounds: 0, practice: 0, fresh: 0 }, H = this.everyone(), o = this.ops();
      return { rounds: d.rounds, practice: d.practice, fresh: d.fresh, players: this.one('SELECT COUNT(*) AS n FROM players WHERE hid = 0').n, now: H.length, alone: H.filter(x => x.st === 'solo').map(x => x.name || 'New player'), guess: this.guess(), ops: { pause: o.pause, warn: o.warn, save: o.save, warnTo: (this.one('SELECT name FROM players WHERE id = ?', o.warnTo) || {}).name || '', phones: this.one('SELECT COUNT(*) AS n FROM phones WHERE id = ?', o.warnTo).n, msg: o.until > now ? o.msg : '', full: o.full === day }, log: this.sql.exec('SELECT at, what FROM adminlog ORDER BY at DESC LIMIT 30').toArray() };
    }
    if (what === 'adm-rooms') return { codes: this.busyRooms() };
    if (what === 'adm-players') {
      const q = nameTag(String(m.q || '').slice(0, 12)).replace(/[%_\\]/g, ''), like = '%' + q + '%';
      return { list: this.sql.exec(`SELECT p.id, p.name, p.coins, p.debt, p.rounds, p.seen, p.blocked FROM players p WHERE p.hid = 0 AND p.name != '' AND ${q ? 'p.tag LIKE ?1' : '?1 = ?1'} ORDER BY p.seen DESC LIMIT 60`, like).toArray().map(x => { const h = this.everyone().find(y => y.id === x.id); return { ...x, st: h ? h.st : null, room: h ? h.room : null }; }).sort((a, b) => !a.st - !b.st).map(x => {
        const f = this.one('SELECT f.n, w.name FROM flow f JOIN players w ON w.id = f.b WHERE f.a = ? AND f.n >= 10 AND f.at > ? ORDER BY f.n DESC', x.id, now - 7 * BANK.DAY), g = this.one('SELECT f.n, w.name FROM flow f JOIN players w ON w.id = f.a WHERE f.b = ? AND f.n >= 10 AND f.at > ? ORDER BY f.n DESC', x.id, now - 7 * BANK.DAY);
        return { ...x, flag: f ? `Lost ${f.n} rounds in a row to ${f.name}` : g ? `Won ${g.n} rounds in a row from ${g.name}` : '' };
      }) };
    }
    if (what === 'adm-block' && p) { this.sql.exec('UPDATE players SET blocked = ? WHERE id = ?', m.on ? 1 : 0, p.id); this.wrote(`${m.on ? 'Blocked' : 'Unblocked'} ${p.name}`); return { ok: true, room: p.room, id: p.id }; }
    if (what === 'adm-name' && p && m.name) { // the old name can't be used again by anyone
      const n = this.freeName(m.name); if (p.tag) this.sql.exec('INSERT OR IGNORE INTO banned (tag) VALUES (?)', p.tag); this.setName(p.id, n); this.wrote(`Changed the name ${p.name} to ${n}`); return { ok: true, name: n };
    }
    if (what === 'adm-set') {
      const x = {}; for (const k of ['pause', 'warn', 'save']) if (typeof m[k] === 'boolean') x[k] = m[k];
      if (m.pause !== undefined) this.wrote(m.pause ? 'Paused online play' : 'Started online play'); if (m.save === false) x.full = 0;
      if (typeof m.warnTo === 'string') { const w = this.owner(m.warnTo); if (!w) return { error: 'No player with that name.' }; x.warnTo = w.id; }
      this.setOps(x); return { ok: true, codes: m.pause ? this.busyRooms() : [] };
    }
    if (what === 'adm-msg') { this.setOps({ msg: m.msg, until: m.msg ? now + BANK.DAY : 0 }); this.wrote(m.msg ? `Message to everyone: ${m.msg}` : 'Removed the message'); return { ok: true }; }
    if (what === 'adm-log') { this.wrote(String(m.text).slice(0, 80)); return {}; }
    if (what === 'adm-watch') { // every ten minutes. pct: used today, or null when Cloudflare didn't say
      const g = this.guess().find(x => x.day === day), pct = m.pct ?? (g ? Math.max(g.time / 13000, g.msgs / 1e5, g.saves / 1e5) * 100 : 0), o = this.ops(), x = {};
      if (o.save && pct >= 90 && o.full !== day) x.full = day;
      if (o.warn && pct >= 80 && o.warned !== day && o.warnTo) { x.warned = day; const keys = await this.pushKeys(); for (const s of this.sql.exec('SELECT * FROM phones WHERE id = ? ORDER BY at DESC LIMIT 5', o.warnTo).toArray()) await sendPush(keys, s, { admin: `${Math.floor(pct)}% of today’s free limit is used.` }); }
      if (Object.keys(x).length) this.setOps(x); return { pct };
    }
    return { error: 'unknown' };
  }
});

// ---------- the worker's side of the admin screen ----------
const LIMIT = { time: 13000, msgs: 1e5, saves: 1e5 };
let usageNow = null; // Cloudflare's answer, kept for a minute
async function usage(env) {
  if (!env.CF_TOKEN || !env.CF_ACCOUNT) return null;
  if (usageNow && Date.now() - usageNow.at < 60e3) return usageNow;
  const from = new Date(Date.now() - 6 * 864e5).toISOString().slice(0, 10), day = s => Date.parse(s + 'T00:00:00Z') / 864e5, bank = env.BANK.idFromName('bank').toString();
  const q = `query($a: String!, $d: Date!, $b: String!) { viewer { accounts(filter: { accountTag: $a }) {
    all: durableObjectsPeriodicGroups(limit: 50, filter: { date_geq: $d }) { sum { activeTime rowsWritten inboundWebsocketMsgCount } dimensions { date } }
    bank: durableObjectsPeriodicGroups(limit: 50, filter: { date_geq: $d, objectId: $b }) { sum { activeTime } dimensions { date } }
    calls: durableObjectsInvocationsAdaptiveGroups(limit: 50, filter: { date_geq: $d }) { sum { requests } dimensions { date } } } } }`;
  try {
    const r = await fetch('https://api.cloudflare.com/client/v4/graphql', { method: 'POST', signal: AbortSignal.timeout(8000), headers: { authorization: 'Bearer ' + env.CF_TOKEN, 'content-type': 'application/json' }, body: JSON.stringify({ query: q, variables: { a: env.CF_ACCOUNT, d: from, b: bank } }) }), j = await r.json();
    const A = j.data && j.data.viewer && j.data.viewer.accounts[0]; if (!A) return { error: String((j.errors && j.errors[0] && j.errors[0].message) || 'Cloudflare gave no numbers').slice(0, 160) };
    const D = {}, at = s => (D[day(s)] ??= { day: day(s), time: 0, msgs: 0, saves: 0, bank: 0 }), gb = x => (x || 0) / 1e6 * .125; // microseconds at 128 MB
    for (const x of A.all || []) { const d = at(x.dimensions.date); d.time += gb(x.sum.activeTime); d.saves += x.sum.rowsWritten || 0; d.msgs += Math.ceil((x.sum.inboundWebsocketMsgCount || 0) / 20); }
    for (const x of A.calls || []) at(x.dimensions.date).msgs += x.sum.requests || 0; for (const x of A.bank || []) at(x.dimensions.date).bank += gb(x.sum.activeTime);
    return usageNow = { at: Date.now(), days: Object.values(D).sort((a, b) => a.day - b.day) };
  } catch (e) { return { error: 'Cloudflare didn’t answer.' }; }
}
const usedPct = d => Math.max(d.time / LIMIT.time, d.msgs / LIMIT.msgs, d.saves / LIMIT.saves) * 100;
const hmac = async (key, text) => b64(await crypto.subtle.sign('HMAC', await crypto.subtle.importKey('raw', utf(key), { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']), utf(text)));
const sameText = async (a, b) => { const k = crypto.randomUUID(); return await hmac(k, String(a)) === await hmac(k, String(b)); }; // takes the same time, right or wrong
const tableAsk = async (env, code, path) => (await env.TABLES.get(env.TABLES.idFromName(code)).fetch('https://table' + path)).json();
async function adminDo(env, m, ip) {
  const P = String(env.ADMIN_PASSWORD || ''); if (P.length < 12) return { error: P ? 'short' : 'nopass' };
  if (m.do === 'login') {
    try { if ((await askBank(env, { what: 'adm-try', ip })).locked) return { error: 'wait' }; } catch (e) {} // also works when the free limit is used up
    if (!await sameText(m.pass, P)) return { error: 'wrong' };
    try { await askBank(env, { what: 'adm-ok', ip }); } catch (e) {}
    const until = Date.now() + 7 * 864e5; return { token: until + '.' + await hmac(P, 'admin:' + until) };
  }
  const [until, sig] = String(m.token || '').split('.'); if (!(+until > Date.now()) || !await sameText(sig, await hmac(P, 'admin:' + until))) return { error: 'login' };
  const bank = (what, x = {}) => askBank(env, { ...x, what: 'adm-' + what }), CODE = TongitsRoom.CODE;
  if (m.do === 'today') { const u = await usage(env); let b; try { b = await bank('today'); } catch (e) { b = { rest: true }; } return { ...b, real: !!(u && u.days), why: u ? u.error || '' : 'nokey', days: u && u.days || b.guess || [], limit: LIMIT, at: Date.now() }; }
  if (m.do === 'rooms') { const c = (await bank('rooms')).codes, L = await Promise.all(c.map(x => tableAsk(env, x, '/admin-info').catch(() => null))); return { rooms: L.filter(x => x && x.code) }; }
  if (m.do === 'close' && CODE.test(m.code || '')) { await tableAsk(env, m.code, '/admin-close?why=closed'); await bank('log', { text: 'Closed room ' + m.code }); return { ok: true }; }
  if (m.do === 'players') return bank('players', { q: m.q });
  if (m.do === 'block') { const r = await bank('block', { id: m.id, on: !!m.on }); if (r.ok && m.on && CODE.test(r.room || '')) await tableAsk(env, r.room, '/admin-kick?pid=' + r.id).catch(() => {}); return { ok: r.ok }; }
  if (m.do === 'name') return bank('name', { id: m.id, name: TongitsRoom.cleanName(m.name) });
  if (m.do === 'msg') return bank('msg', { msg: TongitsRoom.cleanSay(m.msg) });
  if (m.do === 'set') { const r = await bank('set', { pause: m.pause, warn: m.warn, save: m.save, warnTo: m.warnTo === undefined ? undefined : TongitsRoom.cleanName(m.warnTo) }); await Promise.all((r.codes || []).map(c => tableAsk(env, c, '/admin-close?why=rest').catch(() => {}))); return { ok: r.ok, error: r.error }; }
  return { error: 'unknown' };
}
// Tong-its online server for Cloudflare Workers. Built into one file (server.js) by tools/build.py, together with the rules and the room.
// Each room code has its own Durable Object, which sleeps when nothing happens.
class TongitsTable {
  constructor(ctx, env) {
    this.ctx = ctx; this.env = env; this.owed = []; this.paying = false;
    this.rate = new Map();
    ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair('ping', 'pong')); // keeps the line alive without waking the room
    ctx.blockConcurrencyWhile(async () => { this.room = new TongitsRoom.Room(this.host(), await ctx.storage.get('room')); this.owed = (await ctx.storage.get('owed')) || []; this.room.prune(ctx.getWebSockets().map(w => (w.deserializeAttachment() || {}).seat)); });
    if (this.owed.length) ctx.waitUntil(this.payUp());
  }
  sockets(seat) { return this.ctx.getWebSockets().filter(w => (w.deserializeAttachment() || {}).seat === seat); }
  host() {
    return {
      now: () => Date.now(),
      random: () => { const a = new Uint32Array(1); crypto.getRandomValues(a); return a[0] / 4294967296; },
      send: (seat, m) => { const t = JSON.stringify(m); this.sockets(seat).forEach(w => { try { w.send(t); } catch (e) {} }); },
      alive: seat => this.sockets(seat).some(w => { const t = this.ctx.getWebSocketAutoResponseTimestamp(w); return Date.now() - Math.max(t ? +t : 0, w.deserializeAttachment().at) < 30e3; }),
      wake: t => { t === null ? this.ctx.storage.deleteAlarm() : this.ctx.storage.setAlarm(Math.max(t, Date.now() + 1)); },
      save: d => { d ? this.ctx.storage.put('room', d) : this.ctx.storage.delete('room'); },
      drop: (seat, why) => this.sockets(seat).forEach(w => { w.serializeAttachment({ seat: null, at: 0 }); try { w.close(4010, why); } catch (e) {} }),
      move: (from, to, pid) => this.sockets(from).forEach(w => { const a = w.deserializeAttachment(); w.serializeAttachment({ ...a, seat: to, at: Date.now() }); this.tellSit(pid, a.code); }), // someone who asked was let in
      bell: x => { this.ctx.waitUntil(askBank(this.env, { what: 'bell', id: x.to, from: x.from, kind: x.kind, code: x.code, game: x.game }).catch(() => {})); },
      list: (code, table) => { this.listing = { code, table }; this.ctx.waitUntil(this.announce()); },
      pay: list => { this.owed.push({ tx: crypto.randomUUID(), list, room: this.room.d.code }); this.ctx.storage.put('owed', this.owed); this.ctx.waitUntil(this.payUp()); }
    };
  }
  // Tells the bank what the list of open tables should show. Only the newest version matters
  async announce() {
    if (this.telling) return; this.telling = true;
    while (this.listing) { const x = this.listing; this.listing = null; try { await askBank(this.env, { what: 'list', room: x.code, table: x.table }); } catch (e) { this.listing ??= x; setTimeout(() => this.announce(), 3000); break; } }
    this.telling = false;
  }
  // Sends the payments to the bank, one after the other. They are kept until the bank has confirmed them
  async payUp() {
    if (this.paying) return; this.paying = true; let last = null;
    try { while (this.owed.length) { last = await askBank(this.env, { what: 'pay', ...this.owed[0] }); this.room.cuts(last.list); this.owed.shift(); this.ctx.storage.put('owed', this.owed); } }
    catch (e) { last = null; setTimeout(() => this.payUp(), 3000); }
    this.paying = false;
    if (last && !this.owed.length) this.room.paid(last.list);
  }
  async fetch(req) {
    if (req.headers.get('Upgrade') !== 'websocket') {
      const u = new URL(req.url); // the admin paths only come from adminDo: the worker sends no other address with these names
      if (u.pathname === '/admin-info') return Response.json(this.room.info());
      if (u.pathname === '/admin-close') { this.room.closeSoon(u.searchParams.get('why') === 'rest' ? REST : 'This room was closed.'); return Response.json({}); }
      if (u.pathname === '/admin-kick') { this.room.kick(u.searchParams.get('pid')); return Response.json({}); }
      return Response.json(this.room.look()); // before sitting down
    }
    const code = new URL(req.url).pathname.split('/').pop();
    if (this.ctx.getWebSockets().length > 24) return new Response('Too many connections', { status: 429 });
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
      if (at.busy) return; ws.serializeAttachment({ ...at, busy: 1 });
      if (KEY.test(m.key || '')) try {
        const id = await playerId(m.key), w = await askBank(this.env, { what: 'me', id, name: TongitsRoom.cleanName(m.name) });
        if (w.blocked) return ws.close(4004, 'You can’t play online with this name.'); if (w.rest && !this.room.exists) return ws.close(4004, REST);
        m.pid = id; m.coins = w.coins; m.debt = w.debt; if (w.name) m.name = w.name; // the name that belongs to this wallet
      } catch (e) { return ws.close(1013, 'bank'); }
      if (ws.readyState !== 1) return;
      const r = m.watch === true ? this.room.watch(m) : this.room.join(m, at.code);
      if (r.taken) return ws.close(4009, 'taken');
      if (r.error) return ws.close(4004, r.error);
      this.sockets(r.seat).forEach(w => { w.serializeAttachment({ seat: null, code: at.code, at: 0 }); w.close(4001, 'Opened somewhere else'); });
      ws.serializeAttachment({ seat: r.seat, code: at.code, at: Date.now() });
      if (typeof r.seat === 'number') this.tellSit(m.pid, at.code);
      if (!(m.go === true && this.room.go(r.seat))) this.room.sync();
      return;
    }
    if (m.t === 'sit' && typeof at.seat === 'string') return this.sit(ws, at);
    this.room.message(at.seat, m);
    if (m.t === 'leave') { ws.serializeAttachment({ seat: null, code: at.code, at: 0 }); ws.close(1000, 'bye'); }
  }
  tellSit(id, room) { this.ctx.waitUntil(askBank(this.env, { what: 'sit', id, room }).catch(() => {})); }
  // A viewer wants the free seat: look in their wallet first
  async sit(ws, at) {
    const w = this.room.viewers.find(x => x.id === at.seat); if (!w || at.busy) return;
    ws.serializeAttachment({ ...at, busy: 1 }); let r;
    try { r = this.room.sit(at.seat, await askBank(this.env, { what: 'me', id: w.pid, name: w.name })); } catch (e) { r = { error: 'No connection. Try again later.' }; }
    if (r.error) { ws.serializeAttachment(at); try { ws.send(JSON.stringify({ t: 'err', m: r.error })); } catch (e) {} return; }
    this.sockets(r.seat).filter(x => x !== ws).forEach(x => { x.serializeAttachment({ seat: null, code: at.code, at: 0 }); x.close(4001, 'Opened somewhere else'); });
    ws.serializeAttachment({ seat: r.seat, code: at.code, at: Date.now() });
    this.tellSit(w.pid, at.code); this.room.sync();
  }
  tooFast(ws) { const s = Math.floor(Date.now() / 1000), r = this.rate.get(ws); if (!r || r.s !== s) { this.rate.set(ws, { s, n: 1 }); return false; } return ++r.n > 20; }
  lost(ws) { this.rate.delete(ws); const { seat } = ws.deserializeAttachment() || {}; if (seat !== null && seat !== undefined && !this.sockets(seat).some(w => w !== ws && w.readyState === 1)) { ws.serializeAttachment({ seat: null, at: 0 }); this.room.gone(seat); } }
  async webSocketClose(ws) { this.lost(ws); try { ws.close(); } catch (e) {} }
  async webSocketError(ws) { this.lost(ws); }
  async alarm() { this.room.tick(); if (this.owed.length) await this.payUp(); }
}
const cors = { 'access-control-allow-origin': '*' };
const worker = {
  // When the free daily limit is used up, Cloudflare refuses to open the rooms and the bank until 00:00 UTC. Then say so in a way the game understands
  async fetch(req, env) {
    try { return await this.serve(req, env); }
    catch (e) { console.log('failed', e && e.message); return /exceeded|free tier|daily|limit/i.test(String(e && e.message)) ? Response.json({ rest: { at: nextDay() } }, { status: 503, headers: cors }) : Response.json({ error: 'server' }, { status: 500, headers: cors }); }
  },
  async scheduled(event, env) { try { const u = await usage(env), d = u && u.days && u.days.find(x => x.day === bankDay(Date.now())); await askBank(env, { what: 'adm-watch', pct: u && u.days ? (d ? usedPct(d) : 0) : null }); } catch (e) {} },
  async serve(req, env) {
    if (new URL(req.url).pathname === '/line' && req.headers.get('Upgrade') === 'websocket') return env.BANK.get(env.BANK.idFromName('bank')).fetch(req); // the key comes in the first message, never in the address
    const m = new URL(req.url).pathname.match(/^\/room\/([A-Z0-9]{5})$/);
    if (m && TongitsRoom.CODE.test(m[1]) && req.headers.get('Upgrade') === 'websocket') return env.TABLES.get(env.TABLES.idFromName(m[1])).fetch(req);
    const what = (new URL(req.url).pathname.match(/^\/(me|name|retire|gift|top|known|loan|repay|look|rooms|friends|unfriend|invite|alerts|here|ask|answer|practice)$/) || [])[1];
    if (new URL(req.url).pathname === '/admin' && req.method === 'POST') { let b = {}; try { const t = await req.text(); if (t.length < 3000) b = JSON.parse(t) || {}; } catch (e) {} return Response.json(await adminDo(env, b, req.headers.get('cf-connecting-ip') || ''), { headers: { ...cors, 'cache-control': 'no-store' } }); }
    if (what && req.method === 'POST') {
      let b = {}; try { const t = await req.text(); if (t.length < 3000) b = JSON.parse(t) || {}; } catch (e) {}
      if (!KEY.test(b.key || '')) return Response.json({ error: 'key' }, { status: 400, headers: cors });
      if (what === 'look') { const c = String(b.code || ''); const r = TongitsRoom.CODE.test(c) ? await (await env.TABLES.get(env.TABLES.idFromName(c)).fetch('https://table/' + c)).json() : { room: false }; if (!r.room && TongitsRoom.CODE.test(c)) await askBank(env, { what: 'list', room: c, table: null }); return Response.json(r, { headers: cors }); }
      return Response.json(await askBank(env, { what, id: await playerId(b.key), name: TongitsRoom.cleanName(b.name), n: b.n, need: b.need, tx: String(b.tx || ''), ref: b.ref, back: !!b.back, code: b.code, sub: b.sub, off: b.off, game: b.game, pd: !!b.pd, rw: +b.rw || 0, cg: +b.cg || 0, bg: +b.bg || 0, ug: +b.ug || 0, lk: +b.lk || 0, st: String(b.st || ''), room: b.room, yes: b.yes === true, join: b.join === true, d: b.d, ...(what === 'retire' && KEY.test(b.to || '') ? { to: await playerId(b.to) } : {}) }), { headers: cors });
    }
    return new Response('The Tong-its server is running (v3.18).', { headers: { 'content-type': 'text/plain; charset=utf-8' } });
  }
};
export { TongitsTable, TongitsBank };
export default worker;
