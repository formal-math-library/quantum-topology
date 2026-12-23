/-
The Cayley transform from the imaginary to the unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# The Cayley transform

For an imaginary quaternion `x` the quaternion `(1 - x) (1 + x)⁻¹ = 2 (1 + x)⁻¹ - 1` is a unit.  Its
derivative in the direction `w` is `-2 y w y` with `y = (1 + x)⁻¹`.

## Main definitions

* `FurtherProofs.PropertyP.cayleyInv s v`: the quaternion `(1 + x)⁻¹` for `x = s (im v)`.
* `FurtherProofs.PropertyP.cayley s v`: the transform of `x = s (im v)`.

## Main results

* `FurtherProofs.PropertyP.norm_cayley`: it is a unit.
* `FurtherProofs.PropertyP.hasFDerivAt_cayley`: the derivative.
-/

open scoped Quaternion ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The quaternion `(1 + x)⁻¹` for `x` the imaginary part of `s v`. -/
def cayleyInv (s : ℝ) (v : ℍ[ℝ]) : ℍ[ℝ] := (1 + s • v.im)⁻¹

/-- The Cayley transform `(1 - x) (1 + x)⁻¹` of the imaginary part `x` of `s v`. -/
def cayley (s : ℝ) (v : ℍ[ℝ]) : ℍ[ℝ] := (2 : ℝ) • cayleyInv s v - 1

variable (s : ℝ) (v : ℍ[ℝ])

theorem one_le_norm_one_add : 1 ≤ ‖1 + s • v.im‖ := by
  have h := Quaternion.normSq_eq_norm_mul_self (1 + s • v.im)
  rw [Quaternion.normSq_def'] at h
  simp only [Quaternion.re_add, Quaternion.re_one, Quaternion.re_smul, Quaternion.re_im,
    smul_zero, add_zero] at h
  nlinarith [norm_nonneg (1 + s • v.im), sq_nonneg (1 + s • v.im).imI,
    sq_nonneg (1 + s • v.im).imJ, sq_nonneg (1 + s • v.im).imK]

theorem one_add_ne_zero : 1 + s • v.im ≠ 0 :=
  norm_pos_iff.1 (zero_lt_one.trans_le (one_le_norm_one_add s v))

theorem continuous_cayleyInv : Continuous fun p : ℝ × ℍ[ℝ] => cayleyInv p.1 p.2 :=
  (continuous_const.add (continuous_fst.smul
    (Quaternion.continuous_im.comp continuous_snd))).inv₀ fun _ => one_add_ne_zero _ _

theorem norm_cayleyInv_le : ‖cayleyInv s v‖ ≤ 1 := by
  rw [cayleyInv, norm_inv]
  exact inv_le_one_of_one_le₀ (one_le_norm_one_add s v)

theorem star_one_add : star (1 + s • v.im) = 1 - s • v.im := by
  rw [star_add, star_one, Quaternion.star_smul, Quaternion.star_im, smul_neg, sub_eq_add_neg]

theorem cayley_eq : cayley s v = star (1 + s • v.im) * cayleyInv s v := by
  have h : star (1 + s • v.im) = (2 : ℝ) • 1 - (1 + s • v.im) := by
    rw [star_one_add, two_smul]
    abel
  rw [h, sub_mul, cayleyInv, mul_inv_cancel₀ (one_add_ne_zero s v), smul_one_mul, cayley, cayleyInv]

/-- **The Cayley transform is a unit.** -/
theorem norm_cayley : ‖cayley s v‖ = 1 := by
  rw [cayley_eq, norm_mul, norm_star, cayleyInv, norm_inv,
    mul_inv_cancel₀ (zero_lt_one.trans_le (one_le_norm_one_add s v)).ne']

/-- The product with the inverse of the transform. -/
theorem cayleyInv_mul_star_cayley : cayleyInv s v * star (cayley s v) = star (cayleyInv s v) := by
  have h : (1 + s • v.im)⁻¹ * (1 + s • v.im) = 1 := inv_mul_cancel₀ (one_add_ne_zero s v)
  rw [cayley_eq, star_mul, star_star, ← mul_assoc, Quaternion.self_mul_star,
    ← Quaternion.star_mul_self, mul_assoc, cayleyInv, h, mul_one]

/-- **The derivative of the Cayley transform.** -/
theorem hasFDerivAt_cayley : HasFDerivAt (cayley s)
    (-(2 * s) • (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (cayleyInv s v) (cayleyInv s v)).comp
      (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection) v := by
  have h1 : HasFDerivAt (fun w : ℍ[ℝ] => 1 + s • w.im)
      (s • (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection) v := by
    have h2 := ((s • (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection).hasFDerivAt (x := v)).const_add 1
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    show 1 + s • w.im = 1 + s • (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection w
    rw [starProjection_orthogonal_one]
  have h2 := ((hasFDerivAt_inv' (𝕜 := ℝ) (one_add_ne_zero s v)).comp v h1).const_smul (2 : ℝ)
    |>.sub_const 1
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [cayleyInv, smul_smul]

theorem contDiff_cayley : ContDiff ℝ 1 (cayley s) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  have h1 : ContDiffAt ℝ 1 Inv.inv (1 + s • v.im) := by
    simpa [Ring.inverse_eq_inv'] using
      contDiffAt_ringInverse ℝ (n := 1) (Units.mk0 _ (one_add_ne_zero s v))
  have h2 : ContDiffAt ℝ 1 (fun w : ℍ[ℝ] => 1 + s • w.im) v := by
    simp only [← starProjection_orthogonal_one]
    exact contDiffAt_const.add ((s • (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection).contDiff.contDiffAt)
  exact ((h1.comp v h2).const_smul (2 : ℝ)).sub contDiffAt_const

theorem norm_fderiv_cayley_le : ‖fderiv ℝ (cayley s) v‖ ≤ 2 * |s| := by
  rw [(hasFDerivAt_cayley s v).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 := norm_cayleyInv_le s v
  have h2 : ‖(ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection w‖ ≤ ‖w‖ :=
    Submodule.norm_starProjection_apply_le _ w
  have h3 : ‖cayleyInv s v * (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection w * cayleyInv s v‖ ≤ ‖w‖ := by
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * ‖w‖ * 1 := by gcongr
      _ = ‖w‖ := by ring
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, norm_smul, norm_neg, norm_mul, Real.norm_eq_abs,
    abs_two] at h3 ⊢
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

variable {s v}

/-- The formula for the derivative holds for brackets. -/
theorem cayley_lie (a : ℍ[ℝ]) (hv : v.re = 0) :
    (2 * s) • (cayleyInv s v * ⁅a, v⁆ * cayleyInv s v) = cayley s v * a - a * cayley s v := by
  have hz : s • v = (1 + s • v.im) - 1 := by
    rw [add_sub_cancel_left, ← Quaternion.sub_re_self, hv, Quaternion.coe_zero, sub_zero]
  have h1 : cayleyInv s v * (1 + s • v.im) = 1 := inv_mul_cancel₀ (one_add_ne_zero s v)
  have h2 : (1 + s • v.im) * cayleyInv s v = 1 := mul_inv_cancel₀ (one_add_ne_zero s v)
  set y := cayleyInv s v
  set z := 1 + s • v.im
  have h3 : s • (y * ⁅a, v⁆ * y) = y * a - a * y := by
    have h4 : s • ⁅a, v⁆ = a * z - z * a := by
      rw [Ring.lie_def, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, hz]
      noncomm_ring
    rw [← smul_mul_assoc, ← mul_smul_comm, h4, mul_sub, sub_mul, ← mul_assoc, mul_assoc, h2,
      ← mul_assoc, h1, mul_one, one_mul]
  rw [mul_smul, h3, cayley]
  simp only [smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

/-- Conjugation commutes with the transform. -/
theorem cayley_conj {p : ℍ[ℝ]} (hp : p ≠ 0) (hv : v.re = 0) :
    cayleyInv s (p * v * p⁻¹) = p * cayleyInv s v * p⁻¹ ∧
      cayley s (p * v * p⁻¹) = p * cayley s v * p⁻¹ := by
  have him : ∀ {w : ℍ[ℝ]}, w.re = 0 → w.im = w := fun {w} hw => by
    rw [← Quaternion.sub_re_self, hw, Quaternion.coe_zero, sub_zero]
  have h0 : (p * v * p⁻¹).re = 0 := by
    rw [mul_assoc, re_mul_comm, mul_assoc, inv_mul_cancel₀ hp, mul_one, hv]
  have h1 : cayleyInv s (p * v * p⁻¹) = p * cayleyInv s v * p⁻¹ := by
    have h2 : 1 + s • (p * v * p⁻¹) = p * (1 + s • v) * p⁻¹ := by
      rw [mul_add, add_mul, mul_one, mul_inv_cancel₀ hp, mul_smul_comm, smul_mul_assoc]
    rw [cayleyInv, cayleyInv, him h0, him hv, h2, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨h1, ?_⟩
  rw [cayley, cayley, h1, mul_sub, sub_mul, mul_one, mul_inv_cancel₀ hp, mul_smul_comm,
    smul_mul_assoc]

end FurtherProofs.PropertyP
