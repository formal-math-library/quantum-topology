/-
Boundary segments in the triangles cut out by arcs.
-/
import Canon.MarkedSurface.TaggedArc.Realisation

/-!
# Boundary segments

A boundary segment is a side of one of the triangles only.
-/

open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

/-- Two sides of the triangles cut out by arcs that lie on one boundary segment are the same. -/
theorem Realisation.eq_of_side_eq_inr (R : Realisation o T) (e : Fin R.segmentCount)
    (p q : Fin R.faceCount × Fin 3) (hp : R.triangulation.side p.1 p.2 = Sum.inr e)
    (hq : R.triangulation.side q.1 q.2 = Sum.inr e) : p = q :=
  ((R.isBoundaryEdge_iff (Sum.inr e)).2 rfl).unique hp hq

end MarkedSurface
