import Canon.Lemmas.SpineCalculus.OneLoop.NullVectors
import Canon.Published2.Penner.HLength

/-!
# The sides of truncation triangles

The proofs about the one-loop invariant measure the sides of the triangle that a decorated ideal
tetrahedron cuts out of a horosphere by `SpineCalculus.sideVec`.  This is the h-length of the
corner of an ideal triangle, `Published2.Penner.hLength`, over the complex numbers.
-/

namespace Published2.Links.Penner

/-- **The side from `v` to `w` of the truncation triangle at `u` is the h-length** of the corner at
`u` of the triangle `u v w`, for all vectors `u`, `v`, `w` of `ℂ²`. -/
theorem sideVec_eq_hLength (u v w : Fin 2 → ℂ) :
    SpineCalculus.sideVec u v w = Published2.Penner.hLength u v w := by
  simp [SpineCalculus.sideVec, SpineCalculus.brk, Published2.Penner.hLength, Matrix.det_fin_two]

end Published2.Links.Penner
