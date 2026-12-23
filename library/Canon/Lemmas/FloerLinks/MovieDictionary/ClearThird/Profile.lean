/-
Profiles of fingers.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Profiles of fingers

A finger of a strand along the first axis of the plane crosses the lines through the origin of
slope near `1` twice, first upwards and much later downwards, and both times transversally.

## Main definitions

* `FloerLinks.ClearThird.IsRise`: the profiles of such fingers.

## Main results

* `FloerLinks.ClearThird.exists_isRise`, `FloerLinks.ClearThird.exists_hill`,
  `FloerLinks.ClearThird.exists_cutoff`.
-/

noncomputable section

open scoped ContDiff
open Set Real

namespace FloerLinks.ClearThird

/-- The function `exp (-1/x)` is at most `1`. -/
theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact zero_le_one
  · rw [expNegInvGlue, if_neg h.not_ge]
    exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 h.le))

/-- A lower bound of the function `exp (-1/x)`. -/
theorem exp_le_expNegInvGlue {c x : ℝ} (hc : 0 < c) (h : c ≤ x) :
    exp (-c⁻¹) ≤ expNegInvGlue x := by
  rw [expNegInvGlue, if_neg (hc.trans_le h).not_ge]
  exact exp_le_exp.2 (neg_le_neg (inv_anti₀ hc h))

/-- The derivative of the function `exp (-1/x)`. -/
theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- The profile of a finger: it starts after `1`, ends before `N`, is above the line of slope `2`
in between, and where it is near the lines of slope about `1` it is steep or falls. -/
structure IsRise (N : ℝ) (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  nonneg : ∀ y, 0 ≤ f y
  mem_Ioo : ∀ y, f y ≠ 0 → y ∈ Ioo 1 N
  le_of_le : ∀ y ≤ 3, f y ≤ 6 * exp 4
  le : ∀ y, f y ≤ 2 * exp 4 * N
  two_mul_le : ∀ y, 3 / 2 ≤ y → y ≤ N - 1 / 2 → 2 * y ≤ f y
  deriv : ∀ y, y / 2 ≤ f y → f y ≤ 3 / 2 * y → 1 < y → 2 ≤ deriv f y ∨ deriv f y ≤ 0

/-- There are fingers of any length. -/
theorem exists_isRise {N : ℝ} (hN : 5 / 2 ≤ N) : ∃ f, IsRise N f := by
  let φ : ℝ → ℝ := fun y => 2 * exp 4 * (expNegInvGlue (y - 1) * expNegInvGlue (N - y))
  have h0 : ∀ y, 0 ≤ φ y := fun y => by
    have := expNegInvGlue.nonneg (y - 1)
    have := expNegInvGlue.nonneg (N - y)
    positivity
  have h1 : ∀ y, φ y ≠ 0 → y ∈ Ioo 1 N := fun y hy => by
    constructor
    · by_contra h
      exact hy (by simp [φ, expNegInvGlue.zero_of_nonpos (show y - 1 ≤ 0 by linarith)])
    · by_contra h
      exact hy (by simp [φ, expNegInvGlue.zero_of_nonpos (show N - y ≤ 0 from sub_nonpos.2
          (not_lt.1 h))])
  have h2 : ∀ y, φ y ≤ 2 * exp 4 := fun y => by
    have := mul_le_one₀ (expNegInvGlue_le_one (y - 1)) (expNegInvGlue.nonneg (N - y))
      (expNegInvGlue_le_one (N - y))
    exact mul_le_of_le_one_right (by positivity) this
  have h3 : ∀ y, 3 / 2 ≤ y → y ≤ N - 1 / 2 → 2 ≤ φ y := fun y hy hy' => by
    have e1 := exp_le_expNegInvGlue (c := 1 / 2) (by norm_num) (show 1 / 2 ≤ y - 1 by linarith)
    have e2 := exp_le_expNegInvGlue (c := 1 / 2) (by norm_num) (show 1 / 2 ≤ N - y from
        le_sub_comm.1 hy')
    have e3 : exp 4 * (exp (-(1 / 2 : ℝ)⁻¹) * exp (-(1 / 2 : ℝ)⁻¹)) = 1 := by
      rw [← exp_add, ← exp_add]
      norm_num
    have e4 := mul_le_mul e1 e2 (exp_pos _).le (expNegInvGlue.nonneg _)
    have e5 := mul_le_mul_of_nonneg_left e4 (exp_pos 4).le
    rw [e3] at e5
    simp only [φ]
    linarith
  have h4 : ∀ y, HasDerivAt φ (φ y * ((y - 1)⁻¹ ^ 2 - (N - y)⁻¹ ^ 2)) y := fun y => by
    have d1 : HasDerivAt (fun y => expNegInvGlue (y - 1))
        ((y - 1)⁻¹ ^ 2 * expNegInvGlue (y - 1)) y :=
      (hasDerivAt_expNegInvGlue (y - 1)).comp_sub_const y 1
    have d2 : HasDerivAt (fun y => expNegInvGlue (N - y))
        (-((N - y)⁻¹ ^ 2 * expNegInvGlue (N - y))) y :=
      (hasDerivAt_expNegInvGlue (N - y)).comp_const_sub N y
    refine ((d1.mul d2).const_mul (2 * exp 4)).congr_deriv ?_
    simp only [φ]
    ring
  have h5 : ∀ y, HasDerivAt (fun y => y * φ y)
      (φ y * (1 + y * ((y - 1)⁻¹ ^ 2 - (N - y)⁻¹ ^ 2))) y := fun y =>
    ((hasDerivAt_id y).mul (h4 y)).congr_deriv (by simp only [id]; ring)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul
    ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))
  have hpos : ∀ y, φ y ≠ 0 → 0 < y := fun y hy => one_pos.trans (h1 y hy).1
  refine ⟨fun y => y * φ y, contDiff_id.mul hφ, fun y => ?_,
    fun y hy => h1 y (right_ne_zero_of_mul hy), fun y hy => ?_, fun y => ?_, fun y hy hy' => ?_,
    fun y hy hy' hy1 => ?_⟩
  · by_cases hy : φ y = 0
    · rw [hy, mul_zero]
    · exact mul_nonneg (hpos y hy).le (h0 y)
  · by_cases hy' : φ y = 0
    · rw [hy', mul_zero]
      positivity
    · nlinarith [hpos y hy', h2 y, h0 y, exp_pos 4]
  · by_cases hy' : φ y = 0
    · rw [hy', mul_zero]
      positivity
    · nlinarith [hpos y hy', h2 y, h0 y, exp_pos 4, (h1 y hy').2]
  · nlinarith [h3 y hy hy']
  · rw [(h5 y).deriv]
    have hy0 : 0 < y := one_pos.trans hy1
    have l1 : 1 / 2 ≤ φ y := by nlinarith
    have l2 : φ y ≤ 3 / 2 := by nlinarith
    have hyN : y < N := (h1 y ((lt_of_lt_of_le (by norm_num) l1).ne')).2
    have hcase : y < 3 / 2 ∨ N - 1 / 2 < y := by
      by_contra! h
      exact (h3 y h.1 h.2).not_gt (l2.trans_lt (by norm_num))
    have inv1 : ∀ {x : ℝ}, 0 < x → x < 1 / 2 → 4 ≤ x⁻¹ ^ 2 := fun {x} hx hx' => by
      have : 2 ≤ x⁻¹ := by rw [le_inv_comm₀ (by norm_num) hx]; linarith
      nlinarith
    have inv2 : ∀ {x : ℝ}, 1 ≤ x → x⁻¹ ^ 2 ≤ 1 := fun {x} hx => by
      have h1 := inv_le_one_of_one_le₀ hx
      have h2 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx)
      nlinarith
    rcases hcase with h | h
    · left
      have a1 := inv1 (show 0 < y - 1 from sub_pos.2 hy1)
          (sub_lt_iff_lt_add.2 (h.trans_le (by norm_num)))
      have a2 := inv2 (show 1 ≤ N - y by linarith)
      have a3 : 4 ≤ 1 + y * ((y - 1)⁻¹ ^ 2 - (N - y)⁻¹ ^ 2) := by nlinarith
      nlinarith
    · right
      have a1 := inv1 (show 0 < N - y from sub_pos.2 hyN) (sub_lt_comm.1 h)
      have a2 := inv2 (show 1 ≤ y - 1 by linarith)
      have a3 : 1 + y * ((y - 1)⁻¹ ^ 2 - (N - y)⁻¹ ^ 2) ≤ 0 := by nlinarith
      nlinarith [h0 y]

/-- A hill between `-1` and `3` that is high about `0` and `1`. -/
theorem exists_hill : ∃ (f : ℝ → ℝ) (K : ℝ), ContDiff ℝ ∞ f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y, f y ≤ K) ∧
    (∀ y, f y ≠ 0 → y ∈ Ioo (-1) 3) ∧ ∀ y ∈ Icc (-1 / 2) (3 / 2), 4 ≤ f y := by
  refine ⟨fun y => 4 * exp 3 * (expNegInvGlue (y + 1) * expNegInvGlue (3 - y)), 4 * exp 3,
    contDiff_const.mul ((expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))), fun y => ?_, fun y => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · have := expNegInvGlue.nonneg (y + 1)
    have := expNegInvGlue.nonneg (3 - y)
    positivity
  · exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (expNegInvGlue_le_one _)
      (expNegInvGlue.nonneg _) (expNegInvGlue_le_one _))
  · constructor
    · by_contra h
      exact hy (by simp [expNegInvGlue.zero_of_nonpos (show y + 1 ≤ 0 by linarith)])
    · by_contra h
      exact hy (by simp [expNegInvGlue.zero_of_nonpos (show 3 - y ≤ 0 from sub_nonpos.2
          (not_lt.1 h))])
  · have e1 := exp_le_expNegInvGlue (c := 1 / 2) (by norm_num)
      (show 1 / 2 ≤ y + 1 by linarith [hy.1])
    have e2 := exp_le_expNegInvGlue (c := 1) (by norm_num) (show 1 ≤ 3 - y by linarith [hy.2])
    have e3 : exp 3 * (exp (-(1 / 2 : ℝ)⁻¹) * exp (-(1 : ℝ)⁻¹)) = 1 := by
      rw [← exp_add, ← exp_add]
      norm_num
    have e4 := mul_le_mul e1 e2 (exp_pos _).le (expNegInvGlue.nonneg _)
    have e5 := mul_le_mul_of_nonneg_left e4 (exp_pos 3).le
    rw [e3] at e5
    linarith

/-- A cutoff that is `1` up to `M` and changes as slowly as wanted. -/
theorem exists_cutoff (M K : ℝ) (hK : 0 ≤ K) : ∃ (C : ℝ → ℝ) (M' : ℝ), ContDiff ℝ ∞ C ∧
    (∀ y, C y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, |y| ≤ M → C y = 1) ∧ (∀ y, C y ≠ 0 → |y| ≤ M') ∧
      ∀ y t, K * |C (y + t) - C y| ≤ |t| / 2 := by
  have hs : ContDiff ℝ ∞ fun y : ℝ => smoothTransition (2 - y ^ 2) :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have h0 : ∀ y : ℝ, smoothTransition (2 - y ^ 2) ≠ 0 → |y| ≤ 2 := fun y hy => by
    by_contra h
    refine hy (smoothTransition.zero_of_nonpos ?_)
    nlinarith [sq_abs y]
  obtain ⟨c, hc⟩ := hs.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
      fun y hy => abs_le.1 (h0 y hy)) (by simp)
  let R : ℝ := max M (2 * K * c) + 1
  have hR1 : M ≤ R := le_add_of_le_of_nonneg (le_max_left M (2 * K * c)) zero_le_one
  have hR2 : 2 * K * c ≤ R := le_add_of_le_of_nonneg (le_max_right M (2 * K * c)) zero_le_one
  have hR : 0 < R := by
    have : 0 ≤ 2 * K * (c : ℝ) := by positivity
    linarith [le_max_right M (2 * K * c), show R = _ from rfl]
  refine ⟨fun y => smoothTransition (2 - (y / R) ^ 2), 2 * R, hs.comp (contDiff_id.div_const R),
    fun y => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, fun y hy => ?_, fun y hy => ?_,
    fun y t => ?_⟩
  · refine smoothTransition.one_of_one_le ?_
    have h1 : |y / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hR, div_le_one hR]
      exact hy.trans hR1
    nlinarith [sq_abs (y / R), abs_nonneg (y / R)]
  · have h1 := h0 _ hy
    rwa [abs_div, abs_of_pos hR, div_le_iff₀ hR] at h1
  · have h1 := hc.dist_le_mul ((y + t) / R) (y / R)
    simp only [Real.dist_eq] at h1
    have h2 : |(y + t) / R - y / R| = |t| / R := by
      rw [← sub_div, add_sub_cancel_left, abs_div, abs_of_pos hR]
    rw [h2] at h1
    refine (mul_le_mul_of_nonneg_left h1 hK).trans ?_
    rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hR]
    nlinarith [abs_nonneg t]

end FloerLinks.ClearThird

end
