// Makes the game work offline. Online, it always tries for the newest files first.
const CACHE = 'tongits-v3.18';
const FILES = ['./', 'manifest.webmanifest', 'baloo2.woff2', 'nunito.woff2', 'icon-192.png', 'icon-512.png', 'icon-maskable-512.png', 'apple-touch-icon.png'];
self.addEventListener('install', e => {
  self.skipWaiting();
  e.waitUntil(caches.open(CACHE).then(c => c.addAll(FILES)));
});
self.addEventListener('activate', e => {
  // other apps on the same github.io address have their own caches: only remove ours
  e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k.startsWith('tongits-') && k !== CACHE).map(k => caches.delete(k)))).then(() => self.clients.claim()));
});
// An invite from a friend. The server sends { from, code }
self.addEventListener('push', e => {
  let m = {}; try { m = e.data.json(); } catch (x) {}
  if (m.admin) return e.waitUntil(self.registration.showNotification('Kanto Games admin', { body: String(m.admin).slice(0, 120), icon: 'icon-192.png', tag: 'admin', data: { admin: 1 } }));
  const code = /^[A-HJ-NP-Z2-9]{5}$/.test(m.code) ? m.code : '';
  e.waitUntil(self.registration.showNotification('Kanto Games', { body: String(m.from || 'A friend').slice(0, 12) + (m.kind === 'in' ? ' is in your room. Open the game!' : m.kind === 'missed' ? ' wanted to join your room.' : m.kind === 'back' ? ' is back. The room is open!' : ` invites you to play${' ' + (['Pusoy Dos', 'Pusoy', 'Color Game', 'Bingo', 'Unggoy', 'Lucky 9'].includes(m.game) ? m.game : 'Tong-its')}!`), icon: 'icon-192.png', tag: 'invite-' + code, data: { code } }));
});
self.addEventListener('notificationclick', e => {
  e.notification.close(); if (e.notification.data && e.notification.data.admin) return e.waitUntil(self.clients.openWindow(self.registration.scope + 'admin.html'));
  const code = e.notification.data && e.notification.data.code;
  e.waitUntil(self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then(async all => {
    const w = all.find(c => c.url.startsWith(self.registration.scope));
    if (w) { try { await w.focus(); } catch (x) {} if (code) w.postMessage({ invite: code }); return; }
    return self.clients.openWindow(self.registration.scope + (code ? '?invite#room=' + code : ''));
  }));
});
self.addEventListener('fetch', e => {
  const url = new URL(e.request.url);
  if (e.request.method !== 'GET' || url.origin !== location.origin) return;
  const page = e.request.mode === 'navigate'; if (page && !/\/(index\.html)?$/.test(url.pathname)) return; // the admin page is not part of the app
  e.respondWith(caches.open(CACHE).then(async c => {
    const key = page ? './' : e.request;
    try {
      const res = await fetch(e.request, page ? { cache: 'no-cache' } : undefined);
      if (res.ok) c.put(key, res.clone());
      return res;
    } catch (err) {
      return (await c.match(key)) || Response.error();
    }
  }));
});
