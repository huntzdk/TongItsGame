// Makes the game work offline. Online, it always tries for the newest files first.
const CACHE = 'tongits-v3.1';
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
  const code = /^[A-HJ-NP-Z2-9]{5}$/.test(m.code) ? m.code : '';
  e.waitUntil(self.registration.showNotification('Tong-its', { body: `${String(m.from || 'A friend').slice(0, 12)} invites you to play${m.game === 'Pusoy Dos' ? ' Pusoy Dos' : ''}!`, icon: 'icon-192.png', tag: 'invite-' + code, data: { code } }));
});
self.addEventListener('notificationclick', e => {
  e.notification.close(); const code = e.notification.data && e.notification.data.code;
  e.waitUntil(self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then(async all => {
    const w = all.find(c => c.url.startsWith(self.registration.scope));
    if (w) { try { await w.focus(); } catch (x) {} if (code) w.postMessage({ invite: code }); return; }
    return self.clients.openWindow(self.registration.scope + (code ? '?invite#room=' + code : ''));
  }));
});
self.addEventListener('fetch', e => {
  const url = new URL(e.request.url);
  if (e.request.method !== 'GET' || url.origin !== location.origin) return;
  const page = e.request.mode === 'navigate';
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
