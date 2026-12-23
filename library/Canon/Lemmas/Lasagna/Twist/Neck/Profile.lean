/-
The profile of barrels: smooth spheres of revolution that are cylinders in the middle.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.LocalExtr

/-!
# The profile of a barrel

The square of the radius of a barrel at the height `x`: it is `9 / 25` for `|x| ≤ l`, decreases in
`|x|` and reaches zero at `|x| = l + 1 / 2`.  Two of these, one long and one short but shifted,
agree off the unit interval in which a neck lies.

## Main definitions and results

* `Lasagna.TubeNeck.profile l`: the profile.
* `Lasagna.TubeNeck.exists_hasDerivAt_profile`: it decreases away from the middle, strictly
  past the cylinder.
* `Lasagna.TubeNeck.one_lt_sq_add_profile`: the ends of the long barrel lie outside the unit ball.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Lasagna.TubeNeck

/-- The size of the bulge, so that the profile vanishes half a unit past the cylinder. -/
def bulge : ℝ := 9 / 25 * Real.exp 2

/-- The square of the radius of the barrel of half length `l` at the height `x`. -/
def profile (l x : ℝ) : ℝ := 9 / 25 - bulge * (expNegInvGlue (x - l) + expNegInvGlue (-x - l))

theorem bulge_pos : 0 < bulge := by unfold bulge; positivity

theorem contDiff_profile (l : ℝ) : ContDiff ℝ ∞ (profile l) :=
  contDiff_const.sub (contDiff_const.mul
    ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).add
      (expNegInvGlue.contDiff.comp (contDiff_id.neg.sub contDiff_const))))

theorem profile_neg (l x : ℝ) : profile l (-x) = profile l x := by
  rw [profile, profile, neg_neg, add_comm]

theorem profile_le (l x : ℝ) : profile l x ≤ 9 / 25 :=
  sub_le_self _ (mul_nonneg bulge_pos.le
    (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)))

/-- The profile in terms of the distance from the middle. -/
theorem profile_eq_abs {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    profile l x = 9 / 25 - bulge * expNegInvGlue (|x| - l) := by
  unfold profile
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, expNegInvGlue.zero_of_nonpos (show -x - l ≤ 0 from sub_nonpos.2
      (neg_le_iff_add_nonneg.2 (add_nonneg hl h))), add_zero]
  · rw [abs_of_nonpos h, expNegInvGlue.zero_of_nonpos (show x - l ≤ 0 from sub_nonpos.2
      (h.trans hl)), zero_add]

theorem profile_of_abs_le {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (h : |x| ≤ l) : profile l x = 9 / 25 := by
  rw [profile_eq_abs hl, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h), mul_zero, sub_zero]

/-- The profile decreases with the distance from the middle. -/
theorem profile_le_profile {l : ℝ} (hl : 0 ≤ l) {x y : ℝ} (h : |x| ≤ |y|) :
    profile l y ≤ profile l x := by
  rw [profile_eq_abs hl, profile_eq_abs hl]
  have := expNegInvGlue.monotone (sub_le_sub_right h l)
  exact sub_le_sub (by norm_num) (mul_le_mul_of_nonneg_left this bulge_pos.le)

/-- The glue at one half. -/
theorem bulge_mul_half : bulge * expNegInvGlue (1 / 2) = 9 / 25 := by
  have e : expNegInvGlue (1 / 2) = Real.exp (-2) := by
    norm_num [expNegInvGlue]
  rw [bulge, e, mul_assoc, ← Real.exp_add]
  norm_num

theorem profile_end {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (h : |x| = l + 1 / 2) : profile l x = 0 := by
  rw [profile_eq_abs hl, h, add_sub_cancel_left, bulge_mul_half, sub_self]

theorem profile_pos {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (h : |x| < l + 1 / 2) : 0 < profile l x := by
  rw [profile_eq_abs hl]
  rcases le_or_gt (|x| - l) 0 with h0 | h0
  · rw [expNegInvGlue.zero_of_nonpos h0]; norm_num
  · have e : ∀ {t : ℝ}, 0 < t → expNegInvGlue t = Real.exp (-t⁻¹) := fun ht => by
      simp [expNegInvGlue, not_le.2 ht]
    have hlt : expNegInvGlue (|x| - l) < expNegInvGlue (1 / 2) := by
      rw [e h0, e (by norm_num), Real.exp_lt_exp, neg_lt_neg_iff]
      exact inv_strictAnti₀ h0 (by linarith)
    exact sub_pos.2 ((mul_lt_mul_of_pos_left hlt bulge_pos).trans_eq bulge_mul_half)

theorem abs_le_of_profile_nonneg {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (h : 0 ≤ profile l x) :
    |x| ≤ l + 1 / 2 := by
  by_contra hne
  rw [profile_eq_abs hl] at h
  have hlt : 1 / 2 < |x| - l := lt_sub_iff_add_lt'.2 (not_le.1 hne)
  have e : ∀ {t : ℝ}, 0 < t → expNegInvGlue t = Real.exp (-t⁻¹) := fun ht => by
    simp [expNegInvGlue, not_le.2 ht]
  have h' : expNegInvGlue (1 / 2) < expNegInvGlue (|x| - l) := by
    rw [e (show (0 : ℝ) < 1 / 2 by norm_num), e (show 0 < |x| - l by linarith), Real.exp_lt_exp,
      neg_lt_neg_iff]
    exact inv_strictAnti₀ (by norm_num) hlt
  nlinarith [bulge_pos, bulge_mul_half, mul_lt_mul_of_pos_left h' bulge_pos]

/-- **The slope points to the middle.** -/
theorem exists_hasDerivAt_profile {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    ∃ d, HasDerivAt (profile l) d x ∧ x * d ≤ 0 ∧ (l < |x| → x * d < 0) := by
  have he : ∀ t, HasDerivAt expNegInvGlue (deriv expNegInvGlue t) t := fun t =>
    ((expNegInvGlue.contDiff (n := ⊤)).differentiable (by simp) t).hasDerivAt
  have h0 : ∀ t ≤ (0 : ℝ), deriv expNegInvGlue t = 0 := fun t ht =>
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => by
      rw [expNegInvGlue.zero_of_nonpos ht]; exact expNegInvGlue.nonneg s)
  refine ⟨_, ((((he (x - l)).comp x ((hasDerivAt_id x).sub_const l)).add
    ((he (-x - l)).comp x ((hasDerivAt_id x).neg.sub_const l))).const_mul bulge).const_sub (9 / 25),
    ?_⟩
  have h1 : ∀ t, 0 ≤ deriv expNegInvGlue t := fun t => expNegInvGlue.monotone.deriv_nonneg
  have h2 : ∀ t, 0 < t → 0 < deriv expNegInvGlue t := fun t ht => by
    have hd : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
      simpa using (hasDerivAt_inv ht.ne').neg.exp
    rw [(hd.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with y hy
      simp [expNegInvGlue, not_le.2 hy])).deriv]
    positivity
  rcases le_total 0 x with h | h
  · rw [h0 (-x - l) (sub_nonpos.2 (neg_le_iff_add_nonneg.2 (add_nonneg hl h)))]
    refine ⟨by nlinarith [mul_nonneg (mul_nonneg h bulge_pos.le) (h1 (x - l))], fun hx => ?_⟩
    rw [abs_of_nonneg h] at hx
    nlinarith [mul_pos (mul_pos (hl.trans_lt hx) bulge_pos) (h2 (x - l) (sub_pos.2 hx))]
  · rw [h0 (x - l) (sub_nonpos.2 (h.trans hl))]
    refine ⟨by nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 h) bulge_pos.le) (h1 (-x - l))],
      fun hx => ?_⟩
    rw [abs_of_nonpos h] at hx
    nlinarith [mul_pos (mul_pos (hl.trans_lt hx) bulge_pos) (h2 (-x - l) (sub_pos.2 hx))]

/-- The long barrel is the short one moved, past the middle of the short one. -/
theorem profile_shift {x : ℝ} (h : 4 / 5 ≤ x) : profile (4 / 5) x = profile 0 (x - 4 / 5) := by
  rw [profile_eq_abs (by norm_num), profile_eq_abs le_rfl, sub_zero, abs_of_nonneg
      (le_trans (by norm_num) h),
    abs_of_nonneg (sub_nonneg.2 h)]

/-- **The ends of the long barrel are outside the unit ball.** -/
theorem one_lt_sq_add_profile {x : ℝ} (h₁ : 4 / 5 < |x|) (h₂ : |x| ≤ 13 / 10) :
    1 < x ^ 2 + profile (4 / 5) x := by
  rw [profile_eq_abs (by norm_num), ← sq_abs x]
  obtain ⟨s, hs⟩ : ∃ s, |x| = 4 / 5 + s := ⟨|x| - 4 / 5, by ring⟩
  rw [hs] at h₁ h₂ ⊢
  have hs0 : 0 < s := by linarith
  rw [add_sub_cancel_left]
  have e : bulge * expNegInvGlue s = 9 / 25 * Real.exp (2 - s⁻¹) := by
    rw [bulge, show expNegInvGlue s = Real.exp (-s⁻¹) by simp [expNegInvGlue, not_le.2 hs0],
      mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  have hbound : Real.exp (2 - s⁻¹) ≤ 2 * s := by
    have hi : (1 / 2 : ℝ) * s⁻¹ ≤ Real.exp (s⁻¹ - 2) := by
      have := Real.add_one_le_exp (s⁻¹ - 2)
      have : (2 : ℝ) ≤ s⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hs0]
        linarith
      linarith
    rw [show 2 - s⁻¹ = -(s⁻¹ - 2) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _)
        (mul_pos zero_lt_two hs0)]
    exact le_trans (le_of_eq (by field_simp)) hi
  nlinarith [sq_nonneg s]

/-- The short barrels moved to the ends stay inside the unit ball, short of their middles. -/
theorem sq_add_profile_le {x : ℝ} (hx : |x| ≤ 4 / 5) (y : ℝ) : x ^ 2 + profile 0 y ≤ 1 := by
  have := profile_le 0 y
  have : x ^ 2 ≤ (4 / 5) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  linarith

end Lasagna.TubeNeck

end
