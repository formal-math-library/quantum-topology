import Canon.Lemmas.Links2.Proofs.TriangleGluing.Surface

/-!
# Boundary edges of a triangle gluing

A triangle gluing with finitely many triangles has the same data as an official ideal triangulation
of the surface glued from the triangles, and every ideal triangulation of a surface gives a triangle
gluing. In both directions the boundary edges are the same.

## Main results

* `Published2.Links.TriangleGluing.isBoundaryEdge_toSurface_iff`
* `Published2.Links.TriangleGluing.isBoundaryEdge_ofSurface_iff`
-/

namespace Published2.Links.TriangleGluing

open Canon

variable {E F : Type*}

/-- An edge lies on one side only exactly if it is the edge of a unique side. -/
theorem isBoundaryEdge_iff_existsUnique (G : TriangleGluing E F) (e : E) :
    G.IsBoundaryEdge e ↔ ∃! p : F × Fin 3, G.side p.1 p.2 = e := by
  rw [TriangleGluing.IsBoundaryEdge, Set.ncard_eq_one]
  exact exists_congr fun c =>
    Set.eq_singleton_iff_unique_mem (s := {c : F × Fin 3 | G.side c.1 c.2 = e})

/-- The boundary edges of a triangle gluing are the official boundary edges of the surface glued
from its triangles. -/
theorem isBoundaryEdge_toSurface_iff [Finite F] (G : TriangleGluing E F) (e : E) :
    (toSurface G).IsBoundaryEdge e ↔ G.IsBoundaryEdge e :=
  (isBoundaryEdge_iff_existsUnique G e).symm

/-- The official boundary edges of an ideal triangulation of a surface are the boundary edges of its
triangle gluing. -/
theorem isBoundaryEdge_ofSurface_iff {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) (e : E) :
    (ofSurface T).IsBoundaryEdge e ↔ T.IsBoundaryEdge e :=
  isBoundaryEdge_iff_existsUnique (ofSurface T) e

end Published2.Links.TriangleGluing
