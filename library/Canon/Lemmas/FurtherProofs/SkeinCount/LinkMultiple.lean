/-
Multiples of a link in the skein of curve counts.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.LinkNonzero

/-!
# Multiples of a link

## Main results

* `SkeinCount.smul_linkClass_injective`: the multiples of a link by different coefficients differ.
* `SkeinCount.linkClass_empty_notMem_orderSubgroup`: the empty link has no positive order in `z`.
-/

namespace SkeinCount

open Homfly

variable {F : Set ℂ}

/-- The multiples of a link by different coefficients differ. -/
theorem smul_linkClass_injective (L : ClosedLink F) :
    Function.Injective fun r : Scalars => r • linkClass L := fun r s h => by
  have h1 := congrArg (planeValue 1 framingVar⁻¹ isUnit_rootVar_sub_inv) h
  rw [map_smul, map_smul, planeValue_mk] at h1
  exact mul_right_cancel₀ (planeInvariant_ne_zero L) h1

/-- The empty link has no positive order in `z`. -/
theorem linkClass_empty_notMem_orderSubgroup {N : ℤ} (hN : 0 < N) :
    linkClass (ClosedLink.empty F) ∉ orderSubgroup F N := fun h => by
  have h1 := planeValue_mem_weightGroup h
  rw [planeValue_empty, ← HahnSeries.single_zero_one, ← pow_zero circleNumerator,
    single_mem_weightGroup_iff] at h1
  omega

end SkeinCount
