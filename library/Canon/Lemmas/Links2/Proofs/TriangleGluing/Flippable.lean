import Canon.Other.Proofs.Skein.ChekhovFock.Gluing
import Canon.Published2.SideLabelling.Flippable

/-!
# Flippable edges

The edges of a triangle gluing that admit a diagonal exchange, `Canon.TriangleGluing.IsFlippable`,
are the flippable edges `Published2.SideLabelling.IsFlippable` of the labelling of the sides of its
triangles. This holds for all gluings and all edges.
-/

namespace Published2.Links.TriangleGluing

/-- An edge of a triangle gluing admits a diagonal exchange in the sense of the proofs exactly when
it is flippable in the official sense, for the labelling of the sides of the triangles. -/
theorem isFlippable_iff {E F : Type*} (G : Canon.TriangleGluing E F) (e : E) :
    G.IsFlippable e ↔ SideLabelling.IsFlippable G.side e :=
  Iff.rfl

end Published2.Links.TriangleGluing
