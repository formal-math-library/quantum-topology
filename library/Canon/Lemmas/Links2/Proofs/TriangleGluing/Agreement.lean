import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.ModelTransport
import Canon.Published2.SideLabelling.Isomorphism

/-!
# Agreement of triangle gluings

Two triangle gluings agree along a bijection of their edges, `Canon.TriangleGluing.Agrees`, exactly
when this bijection is an isomorphism of the labelled triangles in the official sense,
`Published2.SideLabelling.IsIsomorphism`. This holds for all gluings and all bijections.
-/

namespace Published2.Links.TriangleGluing

/-- Two gluings agree along `β` in the sense of the proofs exactly when `β` is an official
isomorphism between the labellings of the sides of their triangles. -/
theorem agrees_iff {E E' F F' : Type*} (G : Canon.TriangleGluing E F)
    (H : Canon.TriangleGluing E' F') (β : E ≃ E') :
    G.Agrees H β ↔ SideLabelling.IsIsomorphism G.side H.side β :=
  exists_congr fun _ => forall_congr' fun _ => exists_congr fun _ => forall_congr' fun _ => eq_comm

end Published2.Links.TriangleGluing
