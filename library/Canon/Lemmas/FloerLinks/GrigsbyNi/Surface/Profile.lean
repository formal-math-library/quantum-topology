/-
Lemmas only: the profile of a rounded corner.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The profile of a rounded corner

The *rounded absolute value* of width `δ` is a smooth even function of slope at most one that is
the absolute value outside `(-δ, δ)`.  With it the smaller and the larger of two numbers are
rounded off, as are the two branches of a corner run through at unit speed.

## Main definitions

* `FloerLinks.GrigsbyNi.roundAbs`
* `FloerLinks.GrigsbyNi.roundMax`, `FloerLinks.GrigsbyNi.roundMin`
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace FloerLinks.GrigsbyNi

/-- The slope of the rounded absolute value of width one. -/
def roundSlope (x : ℝ) : ℝ := 2 * smoothTransition ((x + 1) / 2) - 1

/-- The slope is smooth. -/
theorem contDiff_roundSlope : ContDiff ℝ ∞ roundSlope :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

/-- The slope is at most one in size. -/
theorem abs_roundSlope_le (x : ℝ) : |roundSlope x| ≤ 1 := by
  have h₀ := smoothTransition.nonneg ((x + 1) / 2)
  have h₁ := smoothTransition.le_one ((x + 1) / 2)
  rw [abs_le, roundSlope]
  constructor <;> linarith

/-- The slope is odd. -/
theorem roundSlope_neg (x : ℝ) : roundSlope (-x) = -roundSlope x := by
  rw [roundSlope, roundSlope, show (-x + 1) / 2 = 1 - (x + 1) / 2 by ring,
    smoothTransition_one_sub]
  ring

/-- From one on the slope is one. -/
theorem roundSlope_of_one_le {x : ℝ} (h : 1 ≤ x) : roundSlope x = 1 := by
  rw [roundSlope, smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- Up to minus one the slope is minus one. -/
theorem roundSlope_of_le_neg_one {x : ℝ} (h : x ≤ -1) : roundSlope x = -1 := by
  rw [roundSlope, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The rounded absolute value of width one. -/
def roundAbsOne (x : ℝ) : ℝ := (∫ y in (1 : ℝ)..x, roundSlope y) + 1

/-- The slope is the derivative of the rounded absolute value of width one. -/
theorem hasDerivAt_roundAbsOne (x : ℝ) : HasDerivAt roundAbsOne (roundSlope x) x :=
  (intervalIntegral.integral_hasDerivAt_right
    (contDiff_roundSlope.continuous.intervalIntegrable _ _)
    (contDiff_roundSlope.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_roundSlope.continuous.continuousAt).add_const 1

/-- The rounded absolute value of width `δ`. -/
def roundAbs (δ s : ℝ) : ℝ := δ * roundAbsOne (s / δ)

variable {δ : ℝ}

/-- The derivative of the rounded absolute value. -/
theorem hasDerivAt_roundAbs (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (roundAbs δ) (roundSlope (s / δ)) s := by
  have h := ((hasDerivAt_roundAbsOne (s / δ)).comp s ((hasDerivAt_id s).div_const δ)).const_mul δ
  refine h.congr_deriv ?_
  field_simp

/-- The rounded absolute value is smooth. -/
theorem contDiff_roundAbs (δ : ℝ) : ContDiff ℝ ∞ (roundAbs δ) := by
  have h : ContDiff ℝ ∞ roundAbsOne := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_roundAbsOne x).differentiableAt, ?_⟩
    rw [funext fun x => (hasDerivAt_roundAbsOne x).deriv]
    exact contDiff_roundSlope
  exact contDiff_const.mul (h.comp (contDiff_id.div_const δ))

/-- The rounded absolute value is even. -/
theorem roundAbs_neg (δ s : ℝ) : roundAbs δ (-s) = roundAbs δ s := by
  have key : ∀ x, roundAbsOne (-x) = roundAbsOne x := by
    have hd : ∀ x, HasDerivAt (fun y => roundAbsOne (-y) - roundAbsOne y) 0 x := fun x => by
      refine (((hasDerivAt_roundAbsOne (-x)).comp x (hasDerivAt_neg x)).sub
        (hasDerivAt_roundAbsOne x)).congr_deriv ?_
      rw [roundSlope_neg]
      ring
    intro x
    have := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
    simp only [neg_zero, sub_self] at this
    linarith
  rw [roundAbs, roundAbs, neg_div, key]

/-- From the width on it is the identity. -/
theorem roundAbs_of_le (hδ : 0 < δ) {s : ℝ} (h : δ ≤ s) : roundAbs δ s = s := by
  have h1 : 1 ≤ s / δ := (one_le_div hδ).2 h
  have : ∫ y in (1 : ℝ)..s / δ, roundSlope y = s / δ - 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun y hy => by
      rw [uIcc_of_le h1] at hy
      exact roundSlope_of_one_le hy.1, intervalIntegral.integral_const]
    simp
  rw [roundAbs, roundAbsOne, this]
  field_simp
  ring

/-- Up to minus the width it is the negative. -/
theorem roundAbs_of_le_neg (hδ : 0 < δ) {s : ℝ} (h : s ≤ -δ) : roundAbs δ s = -s := by
  rw [← roundAbs_neg, roundAbs_of_le hδ (by linarith)]

/-- Outside the width it is the absolute value. -/
theorem roundAbs_of_abs (hδ : 0 < δ) {s : ℝ} (h : δ ≤ |s|) : roundAbs δ s = |s| := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs] at h ⊢
    exact roundAbs_of_le hδ h
  · rw [abs_of_nonpos hs] at h ⊢
    exact roundAbs_of_le_neg hδ (by linarith)

/-- The rounded absolute value has slope at most one. -/
theorem abs_roundAbs_sub_le (hδ : 0 < δ) (s t : ℝ) :
    |roundAbs δ s - roundAbs δ t| ≤ |s - t| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun x _ => (hasDerivAt_roundAbs hδ x).differentiableAt)
    (fun x _ => by
      rw [(hasDerivAt_roundAbs hδ x).deriv, Real.norm_eq_abs]
      exact abs_roundSlope_le _) convex_univ (mem_univ t) (mem_univ s)

/-- It is at least the absolute value. -/
theorem abs_le_roundAbs (hδ : 0 < δ) (s : ℝ) : |s| ≤ roundAbs δ s := by
  rcases le_or_gt δ |s| with h | h
  · exact (roundAbs_of_abs hδ h).ge
  · have h₁ := (abs_le.1 (abs_roundAbs_sub_le hδ δ s)).2
    have h₂ := (abs_le.1 (abs_roundAbs_sub_le hδ (-δ) s)).2
    rw [roundAbs_of_le hδ le_rfl, abs_of_nonneg (by linarith [(abs_lt.1 h).2] : (0 : ℝ) ≤ δ - s)]
      at h₁
    rw [roundAbs_of_le_neg hδ le_rfl,
      abs_of_nonpos (by linarith [(abs_lt.1 h).1] : -δ - s ≤ 0)] at h₂
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- It exceeds the absolute value by at most twice the width. -/
theorem roundAbs_le (hδ : 0 < δ) (s : ℝ) : roundAbs δ s ≤ |s| + 2 * δ := by
  rcases le_or_gt δ |s| with h | h
  · rw [roundAbs_of_abs hδ h]
    linarith
  · have h₁ := (abs_le.1 (abs_roundAbs_sub_le hδ δ s)).1
    have h₂ := (abs_le.1 (abs_roundAbs_sub_le hδ (-δ) s)).1
    rw [roundAbs_of_le hδ le_rfl, abs_of_nonneg (by linarith [(abs_lt.1 h).2] : (0 : ℝ) ≤ δ - s)]
      at h₁
    rw [roundAbs_of_le_neg hδ le_rfl,
      abs_of_nonpos (by linarith [(abs_lt.1 h).1] : -δ - s ≤ 0)] at h₂
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]; linarith
    · rw [abs_of_nonpos hs]; linarith

/-- The larger of two numbers, rounded off. -/
def roundMax (δ p q : ℝ) : ℝ := (p + q + roundAbs δ (p - q)) / 2

/-- The smaller of two numbers, rounded off. -/
def roundMin (δ p q : ℝ) : ℝ := (p + q - roundAbs δ (p - q)) / 2

/-- The rounded maximum is symmetric. -/
theorem roundMax_comm (δ p q : ℝ) : roundMax δ p q = roundMax δ q p := by
  rw [roundMax, roundMax, ← roundAbs_neg δ (q - p), neg_sub, add_comm q p]

/-- The rounded minimum is symmetric. -/
theorem roundMin_comm (δ p q : ℝ) : roundMin δ p q = roundMin δ q p := by
  rw [roundMin, roundMin, ← roundAbs_neg δ (q - p), neg_sub, add_comm q p]

/-- The rounded maximum commutes with translations. -/
theorem roundMax_add (δ p q t : ℝ) : roundMax δ (p + t) (q + t) = roundMax δ p q + t := by
  rw [roundMax, roundMax, add_sub_add_right_eq_sub]
  ring

/-- The rounded minimum commutes with translations. -/
theorem roundMin_add (δ p q t : ℝ) : roundMin δ (p + t) (q + t) = roundMin δ p q + t := by
  rw [roundMin, roundMin, add_sub_add_right_eq_sub]
  ring

/-- Numbers further apart than the width have their maximum. -/
theorem roundMax_of_add_le (hδ : 0 < δ) {p q : ℝ} (h : q + δ ≤ p) : roundMax δ p q = p := by
  rw [roundMax, roundAbs_of_le hδ (by linarith)]
  ring

/-- Numbers further apart than the width have their minimum. -/
theorem roundMin_of_add_le (hδ : 0 < δ) {p q : ℝ} (h : q + δ ≤ p) : roundMin δ p q = q := by
  rw [roundMin, roundAbs_of_le hδ (by linarith)]
  ring

/-- The rounded maximum is at least the maximum. -/
theorem le_roundMax (hδ : 0 < δ) (p q : ℝ) : max p q ≤ roundMax δ p q := by
  have h := abs_le.1 (abs_le_roundAbs hδ (p - q))
  rw [roundMax, max_le_iff]
  constructor <;> linarith

/-- The rounded maximum exceeds the maximum by at most the width. -/
theorem roundMax_le (hδ : 0 < δ) (p q : ℝ) : roundMax δ p q ≤ max p q + δ := by
  have h := roundAbs_le hδ (p - q)
  rw [roundMax]
  rcases le_total p q with hpq | hpq
  · rw [max_eq_right hpq, abs_of_nonpos (sub_nonpos.2 hpq)] at *; linarith
  · rw [max_eq_left hpq, abs_of_nonneg (sub_nonneg.2 hpq)] at *; linarith

/-- The rounded minimum is at most the minimum. -/
theorem roundMin_le (hδ : 0 < δ) (p q : ℝ) : roundMin δ p q ≤ min p q := by
  have h := abs_le.1 (abs_le_roundAbs hδ (p - q))
  rw [roundMin, le_min_iff]
  constructor <;> linarith

/-- The rounded minimum falls short of the minimum by at most the width. -/
theorem le_roundMin (hδ : 0 < δ) (p q : ℝ) : min p q - δ ≤ roundMin δ p q := by
  have h := roundAbs_le hδ (p - q)
  rw [roundMin]
  rcases le_total p q with hpq | hpq
  · rw [min_eq_left hpq, abs_of_nonpos (sub_nonpos.2 hpq)] at *; linarith
  · rw [min_eq_right hpq, abs_of_nonneg (sub_nonneg.2 hpq)] at *; linarith

/-- The rounded maximum is monotone. -/
theorem roundMax_mono (hδ : 0 < δ) {p q p' q' : ℝ} (hp : p ≤ p') (hq : q ≤ q') :
    roundMax δ p q ≤ roundMax δ p' q' := by
  have h := (abs_le.1 (abs_roundAbs_sub_le hδ (p' - q') (p - q))).1
  have : |p' - q' - (p - q)| ≤ (p' - p) + (q' - q) := abs_le.2 ⟨by linarith, by linarith⟩
  rw [roundMax, roundMax]
  linarith

/-- The rounded minimum is monotone. -/
theorem roundMin_mono (hδ : 0 < δ) {p q p' q' : ℝ} (hp : p ≤ p') (hq : q ≤ q') :
    roundMin δ p q ≤ roundMin δ p' q' := by
  have h := (abs_le.1 (abs_roundAbs_sub_le hδ (p' - q') (p - q))).2
  have : |p' - q' - (p - q)| ≤ (p' - p) + (q' - q) := abs_le.2 ⟨by linarith, by linarith⟩
  rw [roundMin, roundMin]
  linarith

/-- The rounded maximum is smooth. -/
theorem contDiff_roundMax (δ : ℝ) : ContDiff ℝ ∞ fun v : ℝ × ℝ => roundMax δ v.1 v.2 :=
  ((contDiff_fst.add contDiff_snd).add
    ((contDiff_roundAbs δ).comp (contDiff_fst.sub contDiff_snd))).div_const 2

/-- The rounded minimum is smooth. -/
theorem contDiff_roundMin (δ : ℝ) : ContDiff ℝ ∞ fun v : ℝ × ℝ => roundMin δ v.1 v.2 :=
  ((contDiff_fst.add contDiff_snd).sub
    ((contDiff_roundAbs δ).comp (contDiff_fst.sub contDiff_snd))).div_const 2

end FloerLinks.GrigsbyNi

end
