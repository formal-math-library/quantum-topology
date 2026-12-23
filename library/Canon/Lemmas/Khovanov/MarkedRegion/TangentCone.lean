/-
Vectors tangent to the boundary of a region that is given by an inequality.
-/
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.DiscreteSubset

/-!
# The boundary of a region that is given by an inequality

## Main results

* `Supplements.MarkedRegion.frontier_preimage_Iic`: if the differential of `u` does not vanish at
  the zeros of `u`, they are the boundary of the region `u ≤ 0`.
* `Supplements.MarkedRegion.fderiv_eq_zero_of_mem_tangentConeAt`: the differential of a function
  vanishes on the vectors that are tangent to a set of zeros.
-/

open Set Filter
open scoped Topology

namespace Supplements.MarkedRegion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}

/-- The boundary of the region `u ≤ 0` is the set of zeros of `u`, if the differential of `u` does
not vanish there. -/
theorem frontier_preimage_Iic (hu : Continuous u) (h : ∀ p, u p = 0 → fderiv ℝ u p ≠ 0) :
    frontier (u ⁻¹' Iic 0) = {p | u p = 0} := by
  refine (frontier_le_subset_eq hu continuous_const).antisymm fun p hp => ?_
  refine ⟨subset_closure (le_of_eq hp), fun hi => h p hp ?_⟩
  refine IsLocalMax.fderiv_eq_zero ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 hi] with q hq
  exact hq.trans hp.ge

/-- The differential of a function vanishes on the vectors tangent to a set of zeros. -/
theorem fderiv_eq_zero_of_mem_tangentConeAt {s : Set E} {p v : E} (hu : DifferentiableAt ℝ u p)
    (hp : u p = 0) (hs : ∀ q ∈ s, u q = 0) (hv : v ∈ tangentConeAt ℝ s p) : fderiv ℝ u p v = 0 := by
  have h : u '' s ⊆ {u p} := image_subset_iff.2 fun q hq => (hs q hq).trans hp.symm
  exact tangentConeAt_subset_zero (fun ha => Infinite.of_accPt ha ((finite_singleton _).subset h))
    (hu.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv)

end Supplements.MarkedRegion
