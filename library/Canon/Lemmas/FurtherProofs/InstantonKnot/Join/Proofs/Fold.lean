/-
The double covering of the plane, branched over two points, and its inverse over a strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The branched covering of joins

The points `u` and `-u⁻¹` are the roots of `u ^ 2 - 2 * z * u - 1`, where `z` is their common image
under `u ↦ (u - u⁻¹) / 2`.

## Main definitions

* `FurtherProofs.InstantonKnot.Join.unfold`: an inverse with values in the right half plane.

## Main results

* `FurtherProofs.InstantonKnot.Join.fold_eq_fold_iff`: the fibres.
* `FurtherProofs.InstantonKnot.Join.fold_mem_slit_iff`: the unit circle covers the segment.
* `FurtherProofs.InstantonKnot.Join.contDiffAt_unfold`: the inverse is smooth over a strip.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- The real part of the image. -/
theorem re_fold (u : ℂ) : (fold u).re = u.re * (1 - (Complex.normSq u)⁻¹) / 2 := by
  rw [fold, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.sub_re,
    Complex.inv_re]
  ring

/-- The imaginary part of the image. -/
theorem im_fold (u : ℂ) : (fold u).im = u.im * (1 + (Complex.normSq u)⁻¹) / 2 := by
  rw [fold, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.sub_im,
    Complex.inv_im]
  ring

/-- The images of the imaginary axis. -/
theorem abs_im_fold {u : ℂ} (hu : u ≠ 0) (h : u.re = 0) :
    |(fold u).im| = (‖u‖ + ‖u‖⁻¹) / 2 := by
  have h0 : u.im ≠ 0 := fun h' => hu (Complex.ext h h')
  have h1 : ‖u‖ = |u.im| := (Complex.abs_im_eq_norm.2 h).symm
  have h2 := abs_pos.2 h0
  rw [im_fold, Complex.normSq_eq_norm_sq, h1, abs_div, abs_mul, abs_two,
    abs_of_pos (show (0 : ℝ) < 1 + (|u.im| ^ 2)⁻¹ by positivity)]
  field_simp

/-- The unit circle is the preimage of the segment. -/
theorem fold_mem_slit_iff {u : ℂ} (hu : u ≠ 0) : fold u ∈ slit ↔ ‖u‖ = 1 := by
  have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  constructor
  · rintro ⟨h1, h2⟩
    rw [re_fold, div_eq_zero_iff, or_iff_left two_ne_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [abs_im_fold hu h1] at h2
      have h3 : ‖u‖ * ‖u‖⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
      have h4 : (‖u‖ - 1) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (‖u‖ - 1)]
    · rw [sub_eq_zero, eq_comm, inv_eq_one, Complex.normSq_eq_norm_sq] at h1
      nlinarith
  · intro h
    have h1 : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, h, one_pow]
    refine ⟨by rw [re_fold, h1]; norm_num, ?_⟩
    rw [im_fold, h1, inv_one, one_add_one_eq_two, mul_div_assoc, div_self two_ne_zero, mul_one,
      ← h]
    exact Complex.abs_im_le_norm u

/-- The fibres of the covering. -/
theorem fold_eq_fold_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    fold u = fold v ↔ u = v ∨ u = -v⁻¹ := by
  have h : (u - v) * (u + v⁻¹) = (u - u⁻¹ - (v - v⁻¹)) * u := by
    field_simp
    ring
  rw [fold, fold, div_left_inj' two_ne_zero, ← sub_eq_zero, ← mul_eq_zero_iff_right hu, ← h,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- The covering is holomorphic. -/
theorem analyticAt_fold {u : ℂ} (hu : u ≠ 0) : AnalyticAt ℂ fold u :=
  (analyticAt_id.sub (analyticAt_id.inv hu)).div analyticAt_const two_ne_zero

/-- The covering is unbranched outside the unit circle. -/
theorem deriv_fold_ne_zero {u : ℂ} (hu : u ≠ 0) (h : ‖u‖ ≠ 1) : deriv fold u ≠ 0 := by
  have h1 : HasDerivAt fold ((1 - -(u ^ 2)⁻¹) / 2) u :=
    ((hasDerivAt_id u).sub (hasDerivAt_inv hu)).div_const 2
  rw [h1.deriv, sub_neg_eq_add]
  refine div_ne_zero (fun h2 => h ?_) two_ne_zero
  have h3 := congrArg norm (eq_neg_of_add_eq_zero_right h2)
  rw [norm_neg, norm_one, norm_inv, inv_eq_one, norm_pow] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 h3

/-- The covering is bounded near the unit circle. -/
theorem norm_fold_le {u : ℂ} (h : 2⁻¹ < ‖u‖) (h' : ‖u‖ < 2) : ‖fold u‖ ≤ 2 := by
  have h0 : ‖u‖⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos h.le
  have h1 := norm_sub_le u u⁻¹
  rw [norm_inv] at h1
  rw [fold, norm_div, Complex.norm_ofNat]
  linarith

/-- An inverse of the covering, with values in the right half plane over the strip of the points
with imaginary part between `-1` and `1`. -/
def unfold (z : ℂ) : ℂ := z + (z ^ 2 + 1) ^ (2⁻¹ : ℂ)

/-- The inverse of the root. -/
theorem unfold_mul (z : ℂ) : unfold z * ((z ^ 2 + 1) ^ (2⁻¹ : ℂ) - z) = 1 := by
  have h : ((z ^ 2 + 1) ^ (2⁻¹ : ℂ)) ^ 2 = z ^ 2 + 1 := Complex.cpow_nat_inv_pow _ two_ne_zero
  rw [unfold]
  linear_combination h

/-- The values of the inverse are not zero. -/
theorem unfold_ne_zero (z : ℂ) : unfold z ≠ 0 := left_ne_zero_of_mul_eq_one (unfold_mul z)

/-- It is an inverse. -/
theorem fold_unfold (z : ℂ) : fold (unfold z) = z := by
  rw [fold, inv_eq_of_mul_eq_one_right (unfold_mul z), unfold]
  ring

/-- The covering is surjective, even outside the open unit disc. -/
theorem exists_fold_eq (z : ℂ) : ∃ u, 1 ≤ ‖u‖ ∧ fold u = z := by
  have h0 := unfold_ne_zero z
  rcases le_total 1 ‖unfold z‖ with h | h
  · exact ⟨unfold z, h, fold_unfold z⟩
  · refine ⟨-(unfold z)⁻¹, ?_, ?_⟩
    · rw [norm_neg, norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 h0)).2 h
    · rw [(fold_eq_fold_iff (neg_ne_zero.2 (inv_ne_zero h0)) h0).2 (Or.inr rfl), fold_unfold]

/-- Over the strip the values lie in the right half plane. -/
theorem re_unfold_pos {z : ℂ} (hz : |z.im| < 1) : 0 < (unfold z).re := by
  have h0 := unfold_ne_zero z
  refine lt_of_le_of_ne ?_ fun h => ?_
  · have h1 : (unfold z).re * (1 + (Complex.normSq (unfold z))⁻¹) =
        2 * ((z ^ 2 + 1) ^ (2⁻¹ : ℂ)).re := by
      have h2 := congrArg Complex.re (inv_eq_of_mul_eq_one_right (unfold_mul z))
      rw [Complex.inv_re, Complex.sub_re, div_eq_mul_inv] at h2
      rw [mul_add, h2, unfold, Complex.add_re]
      ring
    have h2 := inv_nonneg.2 (Complex.normSq_nonneg (unfold z))
    rw [← mul_nonneg_iff_of_pos_right (add_pos_of_pos_of_nonneg one_pos h2), h1,
      Complex.cpow_inv_two_re]
    positivity
  · have h1 := abs_im_fold h0 h.symm
    rw [fold_unfold] at h1
    have h2 := norm_pos_iff.2 h0
    have h3 : ‖unfold z‖ * ‖unfold z‖⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
    nlinarith [sq_nonneg (‖unfold z‖ - ‖unfold z‖⁻¹), inv_pos.2 h2]

/-- The right half of the strip corresponds to the outside of the unit circle. -/
theorem one_lt_norm_unfold_iff {z : ℂ} (hz : |z.im| < 1) : 1 < ‖unfold z‖ ↔ 0 < z.re := by
  have h0 := re_unfold_pos hz
  have h1 : 0 < ‖unfold z‖ := norm_pos_iff.2 (unfold_ne_zero z)
  have h2 : z.re = (unfold z).re * (1 - (‖unfold z‖ ^ 2)⁻¹) / 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← re_fold, fold_unfold]
  rw [h2, div_pos_iff_of_pos_right two_pos, mul_pos_iff_of_pos_left h0, sub_pos,
    inv_lt_one₀ (by positivity), one_lt_sq_iff₀ h1.le]

/-- The inverse is smooth over the strip. -/
theorem contDiffAt_unfold {z : ℂ} (hz : |z.im| < 1) : ContDiffAt ℝ ∞ unfold z := by
  have h : z ^ 2 + 1 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, or_iff_not_imp_right, not_not]
    intro h
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im] at h ⊢
    have h1 := abs_lt.1 hz
    nlinarith [mul_self_nonneg z.re]
  have h1 : AnalyticAt ℂ (fun z : ℂ => z ^ 2 + 1) z := by fun_prop
  have h2 : AnalyticAt ℂ unfold z := analyticAt_id.add (h1.cpow analyticAt_const h)
  exact h2.contDiffAt.restrict_scalars ℝ

end FurtherProofs.InstantonKnot.Join
