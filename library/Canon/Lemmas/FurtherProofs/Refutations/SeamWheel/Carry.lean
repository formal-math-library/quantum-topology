/-
Motions of a point of the half space that keep the relative position of another one.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.RelativePosition

/-!
# Carrying a point along

The position of a point relative to a lower one is kept when the motion of the lower point carries
it along by a linear map.  The derivative of the relative position is the difference from that.

## Main definitions

* `FurtherProofs.SeamWheel.carry`: the linear map.

## Main results

* `FurtherProofs.SeamWheel.carry_carry`: carrying along in two steps.
* `FurtherProofs.SeamWheel.hasFDerivAt_relativePosition`: the derivative.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

variable {n : ℕ}

theorem relativePosition_apply_zero (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    relativePosition u v 0 = (v 0)⁻¹ * u 0 := by
  simp [relativePosition, horizontalLift_apply_zero]

theorem relativePosition_apply {i : Fin (n + 1)} (hi : i ≠ 0)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    relativePosition u v i = (v 0)⁻¹ * (u i - v i) := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
  simp [relativePosition, horizontalLift_apply_succ, horizontalProj_apply]

/-- How a motion of the lower point `v` carries along the point `u`, so that its relative position
stays the same. -/
def carry (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (horizontalLift n).comp (horizontalProj n) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).smulRight (relativePosition u v)

theorem carry_apply (u v e : EuclideanSpace ℝ (Fin (n + 1))) :
    carry u v e = horizontalLift n (horizontalProj n e) + e 0 • relativePosition u v :=
  rfl

/-- A horizontal motion carries everything along. -/
theorem carry_apply_of_apply_zero {e : EuclideanSpace ℝ (Fin (n + 1))} (he : e 0 = 0)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) : carry u v e = e := by
  have h := horizontalLift_add_vertical e
  rw [he, zero_smul, add_zero] at h
  rw [carry_apply, he, zero_smul, add_zero, h]

theorem carry_apply_unit_zero (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    carry u v (EuclideanSpace.single 0 1) = relativePosition u v := by
  have h : horizontalProj n (EuclideanSpace.single 0 1) = 0 := by
    ext j
    simp [horizontalProj_apply]
  rw [carry_apply, h, map_zero, zero_add]
  simp

/-- Carrying along in two steps. -/
theorem carry_carry {u v w : EuclideanSpace ℝ (Fin (n + 1))} (hv : v 0 ≠ 0) (hw : w 0 ≠ 0)
    (e : EuclideanSpace ℝ (Fin (n + 1))) : carry u v (carry v w e) = carry u w e := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [carry_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, horizontalLift_apply_zero,
      relativePosition_apply_zero, zero_add]
    field_simp
  · simp only [carry_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, horizontalLift_apply_zero,
      horizontalLift_apply_succ, horizontalProj_apply, relativePosition_apply_zero,
      relativePosition_apply (Fin.succ_ne_zero j), zero_add]
    field_simp
    ring

/-- **The derivative of the relative position** measures the motion against the carried one. -/
theorem hasFDerivAt_relativePosition
    {z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))} (hz : z.2 0 ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      relativePosition z.1 z.2) ((z.2 0)⁻¹ • (ContinuousLinearMap.fst ℝ _ _ -
        (carry z.1 z.2).comp (ContinuousLinearMap.snd ℝ _ _))) z := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      (z.2 0)⁻¹) (-((z.2 0) ^ 2)⁻¹ • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
        (ContinuousLinearMap.snd ℝ _ _))) z :=
    (hasDerivAt_inv hz).comp_hasFDerivAt z
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1))) _)).hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      z.1 - horizontalLift n (horizontalProj n z.2)) (ContinuousLinearMap.fst ℝ _ _ -
        ((horizontalLift n).comp (horizontalProj n)).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
    (ContinuousLinearMap.fst ℝ _ _ - ((horizontalLift n).comp (horizontalProj n)).comp
      (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt
  refine (h0.smul h1).congr_fderiv (ContinuousLinearMap.ext fun e => ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    carry_apply, relativePosition, PiLp.proj_apply]
  module

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
