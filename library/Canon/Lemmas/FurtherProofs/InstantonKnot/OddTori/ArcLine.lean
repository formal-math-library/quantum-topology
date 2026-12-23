/-
A smooth periodic function which is constant on an arc and small elsewhere.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Functions which are small off an arc

A circle of length one has a positive smooth function with a given value on an arc, whose integral
over the rest of the circle is as small as one likes.

## Main result

* `FurtherProofs.InstantonKnot.exists_periodic_eqOn_arc`
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

namespace FurtherProofs.InstantonKnot

/-- The integral of a function between two bounds. -/
private theorem integral_bounds {w : ℝ → ℝ} (hw : Continuous w) {a b c C : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, c ≤ w t ∧ w t ≤ C) :
    c * (b - a) ≤ ∫ t in a..b, w t ∧ ∫ t in a..b, w t ≤ C * (b - a) := by
  have h1 := integral_mono_on (μ := volume) hab (continuous_const.intervalIntegrable a b)
    (hw.intervalIntegrable a b) fun t ht => (h t ht).1
  have h2 := integral_mono_on (μ := volume) hab (hw.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b) fun t ht => (h t ht).2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1 h2
  exact ⟨h1, h2⟩

/-- **A positive smooth function on the circle** which has the value `v` on an arc and whose
integral over the other points is at most `ε`. -/
theorem exists_periodic_eqOn_arc {v m d ε : ℝ} (hv : 0 < v) (hd : 0 < d) (hd' : 2 * d < 1)
    (hε : 0 < ε) : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ t, 0 < w t) ∧ Function.Periodic w 1 ∧
      (∀ t ∈ Icc (m - d) (m + d), w t = v) ∧ 2 * d * v ≤ ∫ t in 0..1, w t ∧
        ∫ t in 0..1, w t ≤ 2 * d * v + ε := by
  -- a slightly longer arc and a small value
  obtain ⟨e, he, he'⟩ := exists_between (lt_min (by linarith : d < 1 / 2)
    (by have := div_pos hε (by positivity : 0 < 4 * v); linarith : d < d + ε / (4 * v)))
  obtain ⟨he₁, he₂⟩ := lt_min_iff.1 he'
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min one_pos (div_pos hε (by positivity : 0 < 2 * v)))
  obtain ⟨hδ₁, hδ₂⟩ := lt_min_iff.1 hδ'
  have he₃ : 4 * v * (e - d) < ε := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * v)).1 (by linarith : e - d < ε / (4 * v))
    linarith
  have hδ₃ : 2 * v * δ < ε := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * v)).1 hδ₂
    linarith
  have hc : cos (2 * π * e) < cos (2 * π * d) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  let f (t : ℝ) : ℝ := smoothTransition
    ((cos (2 * π * (t - m)) - cos (2 * π * e)) / (cos (2 * π * d) - cos (2 * π * e)))
  have hf : ContDiff ℝ ∞ f := smoothTransition.contDiff.comp (by fun_prop)
  have hf0 (t : ℝ) : 0 ≤ f t := smoothTransition.nonneg _
  have hf1 (t : ℝ) : f t ≤ 1 := smoothTransition.le_one _
  have hcos {t a : ℝ} (ht : |t - m| ≤ a) (ha : a ≤ 1 / 2) :
      cos (2 * π * a) ≤ cos (2 * π * (t - m)) := by
    rw [← cos_abs (2 * π * (t - m)), abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) (by gcongr)
  have hcos' {t a : ℝ} (ha : 0 ≤ a) (ht : a ≤ |t - m|) (ht' : |t - m| ≤ 1 / 2) :
      cos (2 * π * (t - m)) ≤ cos (2 * π * a) := by
    rw [← cos_abs (2 * π * (t - m)), abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) (by gcongr)
  let w (t : ℝ) : ℝ := v * (δ + (1 - δ) * f t)
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (contDiff_const.add (contDiff_const.mul hf))
  have hwp : Function.Periodic w 1 := fun t => by
    show v * (δ + (1 - δ) * smoothTransition _) = v * (δ + (1 - δ) * smoothTransition _)
    rw [show 2 * π * (t + 1 - m) = 2 * π * (t - m) + 2 * π by ring, cos_add_two_pi]
  have hw0 (t : ℝ) : 0 ≤ w t ∧ w t ≤ v := by
    have := mul_nonneg (by linarith : 0 ≤ 1 - δ) (hf0 t)
    have := mul_le_of_le_one_right (by linarith : 0 ≤ 1 - δ) (hf1 t)
    exact ⟨by positivity, mul_le_of_le_one_right hv.le (by linarith)⟩
  have hwd (t : ℝ) (ht : t ∈ Icc (m - d) (m + d)) : w t = v := by
    have h1 : f t = 1 := smoothTransition.one_of_one_le ((one_le_div (by linarith)).2
      (sub_le_sub_right (hcos (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by linarith)) _))
    simp only [w, h1]
    ring
  have hwe {t : ℝ} (ht : e ≤ |t - m|) (ht' : |t - m| ≤ 1 / 2) : w t = v * δ := by
    have h1 : f t = 0 := smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (hcos' (by linarith) ht ht')) (by linarith))
    simp [w, h1]
  -- the integral over one period
  have key (r : ℝ) : ∫ t in 0..1, w t = (∫ t in (m - 1 / 2)..(m - r), w t) +
      (∫ t in (m - r)..(m + r), w t) + ∫ t in (m + r)..(m + 1 / 2), w t := by
    have h1 := hwp.intervalIntegral_add_eq 0 (m - 1 / 2)
    rw [zero_add, show m - 1 / 2 + 1 = m + 1 / 2 by ring] at h1
    rw [h1, integral_add_adjacent_intervals, integral_add_adjacent_intervals]
    all_goals exact hw.continuous.intervalIntegrable _ _
  refine ⟨w, hw, fun t => ?_, hwp, hwd, ?_, ?_⟩
  · have := mul_nonneg (by linarith : 0 ≤ 1 - δ) (hf0 t)
    positivity
  · have h1 := (integral_bounds hw.continuous (by linarith : m - 1 / 2 ≤ m - d) fun t _ => hw0 t).1
    have h2 := (integral_bounds hw.continuous (by linarith : m - d ≤ m + d) fun t ht =>
      ⟨(hwd t ht).ge, (hwd t ht).le⟩).1
    have h3 := (integral_bounds hw.continuous (by linarith : m + d ≤ m + 1 / 2) fun t _ => hw0 t).1
    rw [key d]
    linarith
  · have h1 := (integral_bounds hw.continuous (by linarith : m - 1 / 2 ≤ m - e) fun t ht =>
      ⟨(hw0 t).1, (hwe (le_abs.2 (.inr (by linarith [ht.2]))) (abs_le.2
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)).le⟩).2
    have h2 := (integral_bounds hw.continuous (by linarith : m - e ≤ m + e) fun t _ => hw0 t).2
    have h3 := (integral_bounds hw.continuous (by linarith : m + e ≤ m + 1 / 2) fun t ht =>
      ⟨(hw0 t).1, (hwe (le_abs.2 (.inl (by linarith [ht.1]))) (abs_le.2
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)).le⟩).2
    rw [key e]
    nlinarith [mul_pos hv hδ]

end FurtherProofs.InstantonKnot
