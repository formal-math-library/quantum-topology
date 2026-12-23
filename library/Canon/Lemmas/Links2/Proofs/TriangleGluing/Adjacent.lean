import Canon.Lemmas.Links2.Proofs.TriangleGluing.Vertex
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Ears
import Canon.Published2.Triangulation.Adjacent

/-!
# Triangles with a common edge

Two triangles of a triangle gluing meet, `Canon.TriangleGluing.FacesMeet`, exactly when they are
adjacent in the official triangulation with the same sides. This holds for all gluings of finitely
many triangles.
-/

namespace Published2.Links.TriangleGluing

/-- Two triangles of a gluing of finitely many triangles meet in the sense of the proofs exactly
when they are adjacent in the official sense. -/
theorem facesMeet_iff {E F : Type} [Fintype E] [DecidableEq E] [Fintype F]
    (G : Canon.TriangleGluing E F) (f g : F) :
    G.FacesMeet f g ↔ Triangulation.AreAdjacent (toTriangulation G) f g :=
  Iff.rfl

end Published2.Links.TriangleGluing
