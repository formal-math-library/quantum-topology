/-
The tetrahedron cut at all corners is the official truncated tetrahedron.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.CornerChart
import Canon.Topology.Triangulation.Ideal

/-!
# The cut tetrahedron

`SpineCalculus.cutTetrahedron` is the tetrahedron with all four corners cut off.  The official
`truncatedTetrahedron` cuts off the corners that are marked.

## Main results

* `Published2.Links.SpineCalculus.cutTetrahedron_eq_iff`: the two agree when all corners are
  marked, and only then.
-/

namespace Published2.Links.SpineCalculus

/-- **The tetrahedron `SpineCalculus.cutTetrahedron` is the official truncated tetrahedron** with
the marked corners `I` exactly when all four corners are marked. -/
theorem cutTetrahedron_eq_iff (I : Fin 4 → Prop) :
    SpineCalculus.cutTetrahedron = truncatedTetrahedron I ↔ ∀ k, I k := by
  constructor
  · intro h k
    by_contra hk
    have hv : (Pi.single k 1 : Fin 4 → ℝ) ∈ truncatedTetrahedron I := by
      refine ⟨single_mem_stdSimplex ℝ k, fun j hj => ?_⟩
      have hjk : j ≠ k := by
        rintro rfl
        exact hk hj
      rw [Pi.single_eq_of_ne hjk]
      norm_num
    rw [← h] at hv
    have := hv.2 k
    rw [Pi.single_eq_same] at this
    norm_num at this
  · intro h
    ext x
    simp [SpineCalculus.cutTetrahedron, truncatedTetrahedron, h]

end Published2.Links.SpineCalculus
