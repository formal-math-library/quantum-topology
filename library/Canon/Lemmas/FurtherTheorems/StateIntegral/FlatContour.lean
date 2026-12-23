/-
The state integral of the figure-eight knot converges only over planes that are not turned up.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourIndependence

/-!
# The contours of the state integral of the figure-eight knot

In the two variables of the figure-eight knot the quadratic form is the square of the sum.  To the
right the two quantum dilogarithms turn it into `-2 x y`, so the integrand grows like the
exponential of the product of the variables as soon as one of the two lines is turned up.

## Main results

* `Supplements.StateIntegral.eq_zero_of_integrable_square`: the integrand is integrable only over
  products of horizontal lines.
-/

noncomputable section

open Complex Finset MeasureTheory

open scoped Matrix Real

namespace Supplements.StateIntegral

section Measure

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {B : ι → ℕ} {b : ℂ} {c : ι → ℂ} {e d : ι → ℝ}

/-- The integrand is continuous along a product of lines below the poles. -/
theorem continuous_dilogIntegrand_contourPoint (hb : 0 < b.re) (h : ∀ j, 0 ≤ d j ∧
    d j * |b.im| < b.re ∧ e j + d j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) :
    Continuous fun t => dilogIntegrand (faddeevPhiC b) A B c (contourPoint e d t) := by
  have hc : Continuous (contourPoint e d) := continuous_pi fun j => by
    simp only [contourPoint]
    fun_prop
  refine continuous_iff_continuousAt.2 fun t => ContinuousAt.comp
    (g := dilogIntegrand (faddeevPhiC b) A B c) (differentiableAt_dilogIntegrand fun j =>
      FurtherNotions.differentiableAt_faddeevPhiC_right hb (StateIntegral.ne_pole hb (h j).1 (h j).2.1
        (h j).2.2 ?_)).continuousAt hc.continuousAt
  simp [contourPoint]

/-- **The factor of the measure does not matter for convergence**: over a product of lines below the
poles the integrand is integrable with the derivative of the lines as a factor exactly if it is
without. -/
theorem integrable_dilogIntegrand_mul_iff (hb : 0 < b.re) (h : ∀ j, 0 ≤ d j ∧
    d j * |b.im| < b.re ∧ e j + d j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) :
    (Integrable fun t => dilogIntegrand (faddeevPhiC b) A B c (contourPoint e d t) *
      ∏ j, (1 + d j * ((t j).sign : ℝ) * I)) ↔
        Integrable fun t => dilogIntegrand (faddeevPhiC b) A B c (contourPoint e d t) := by
  have hc := (continuous_dilogIntegrand_contourPoint (A := A) (B := B) (c := c) hb
    h).aestronglyMeasurable (μ := volume)
  have hm : Measurable fun t : ι → ℝ => ∏ j, (1 + d j * ((t j).sign : ℝ) * I) :=
    Finset.measurable_prod _ fun j _ => ((measurable_ofReal.comp (measurable_sign.comp
      (measurable_pi_apply j))).const_mul _ |>.mul_const I).const_add 1
  refine ⟨fun hi => hi.mono hc (.of_forall fun t => ?_), fun hi =>
    (hi.norm.mul_const (∏ j, (1 + |d j|))).mono' (hc.mul hm.aestronglyMeasurable)
      (.of_forall fun t => ?_)⟩
  · rw [norm_mul, norm_prod]
    refine le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod fun j _ => ?_)
    refine le_trans ?_ (abs_re_le_norm _)
    simp
  · rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left (prod_le_prod (fun j _ => norm_nonneg _) fun j _ =>
      (norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one, norm_mul, norm_I, mul_one, norm_mul, norm_real, norm_real, Real.norm_eq_abs]
    refine add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) ?_)
    rcases Real.sign_apply_eq (t j) with h | h | h <;> simp [h]

end Measure

variable {b : ℂ} {c : Bool → ℂ} {e d t : Bool → ℝ}

/-- The growth of the integrand with the square of the sum as its quadratic form, to the right. -/
theorem growthExponent_square (ht : ∀ j, 0 ≤ t j) (y : Bool → ℝ) :
    growthExponent (Matrix.of fun _ _ => 1) 1 c t y =
      2 * π * (t false * y true + t true * y false) +
        ∑ j, 2 * π * ((c j).re * t j - (c j).im * y j) := by
  simp only [growthExponent, Fintype.sum_bool, Matrix.of_apply, max_eq_left (ht _), Pi.one_apply]
  push_cast
  ring

/-- **No line may be turned up**: if the integrand with the square of the sum as its quadratic form
is integrable over a product of two lines below the poles, then these are horizontal. -/
theorem eq_zero_of_integrable_square (hb : 0 < b.re)
    (h : ∀ j, 0 < e j ∧ 0 ≤ d j ∧ d j * |b.im| < b.re ∧
      e j + d j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2)
    (hi : Integrable fun t => dilogIntegrand (faddeevPhiC b) (Matrix.of fun _ _ => 1) 1 c
      (contourPoint e d t)) : d = 0 := by
  by_contra hd
  obtain ⟨C, hC⟩ := exists_growsAsDilog hb fun j => (h j).2
  have hS (t : Bool → ℝ) (j : Bool) : contourPoint e d t j ∈
      {x : ℂ | 0 ≤ x.im ∧ ∃ j, x.im ≤ e j + d j * |x.re|} := by
    have h1 : (contourPoint e d t j).im = e j + d j * |t j| := by simp [contourPoint]
    have h2 : (contourPoint e d t j).re = t j := by simp [contourPoint]
    exact ⟨h1 ▸ add_nonneg (h j).1.le (mul_nonneg (h j).2.1 (abs_nonneg _)), j, by rw [h1, h2]⟩
  set K := ∑ j : Bool, ((1 : Bool → ℕ) j : ℝ) * C
  have hD : 0 < d false + d true := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hd
    have h0 := (h false).2.1
    have h1 := (h true).2.1
    have hj := lt_of_le_of_ne (h j).2.1 (Ne.symm hj)
    cases j <;> linarith
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ j, 2 * π * (|(c j).re| + |(c j).im| * (e j + d j)) ≤ L :=
    have h0 (j : Bool) : 0 ≤ 2 * π * (|(c j).re| + |(c j).im| * (e j + d j)) :=
      mul_nonneg Real.two_pi_pos.le (add_nonneg (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (add_nonneg (h j).1.le (h j).2.1)))
    ⟨_, sum_nonneg fun j _ => h0 j, fun j => single_le_sum (fun j _ => h0 j) (mem_univ j)⟩
  obtain ⟨T, hT1, hT⟩ : ∃ T : ℝ, 1 ≤ T ∧ L + |K| ≤ π * (d false + d true) * T :=
    ⟨max 1 ((L + |K|) / (π * (d false + d true))), le_max_left _ _, by
      rw [← div_le_iff₀' (by positivity)]
      exact le_max_right _ _⟩
  -- far to the right the integrand is at least one
  have key (t : Bool → ℝ) (ht : ∀ j, T ≤ t j) : 1 ≤ ‖dilogIntegrand (faddeevPhiC b)
      (Matrix.of fun _ _ => 1) 1 c (contourPoint e d t)‖ := by
    have ht0 (j : Bool) : 0 ≤ t j := by linarith [ht j]
    refine le_trans (Real.one_le_exp ?_) (norm_dilogIntegrand_bounds hC (hS t)).1
    have h1 : (fun j => (contourPoint e d t j).re) = t := by
      ext j
      simp [contourPoint]
    have h2 : (fun j => (contourPoint e d t j).im) = fun j => e j + d j * t j := by
      ext j
      simp [contourPoint, abs_of_nonneg (ht0 j)]
    rw [h1, h2, growthExponent_square ht0]
    have h3 (j : Bool) : -(L * t j) ≤ 2 * π * ((c j).re * t j - (c j).im * (e j + d j * t j)) := by
      have h4 : e j ≤ e j * t j := le_mul_of_one_le_right (h j).1.le (hT1.trans (ht j))
      have h5 := mul_le_mul_of_nonneg_right (neg_abs_le (c j).re) (ht0 j)
      have h6 := mul_le_mul_of_nonneg_right (le_abs_self (c j).im)
        (add_nonneg (h j).1.le (mul_nonneg (h j).2.1 (ht0 j)))
      have h7 := mul_le_mul_of_nonneg_left (add_le_add_left h4 (d j * t j)) (abs_nonneg (c j).im)
      have h8 := mul_le_mul_of_nonneg_right (hL j) (ht0 j)
      have h9 : 2 * π * (-|(c j).re| * t j - |(c j).im| * (e j * t j + d j * t j)) ≤
          2 * π * ((c j).re * t j - (c j).im * (e j + d j * t j)) :=
        mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le
      refine le_trans ?_ h9
      linarith
    have h4 : T * t false ≤ t false * t true := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (ht true) (ht0 false)
    have h5 : T * t true ≤ t false * t true := mul_le_mul_of_nonneg_right (ht false) (ht0 true)
    have h6 : π * (d false + d true) * (T * t false + T * t true) ≤
        2 * π * (t false * (e true + d true * t true) +
          t true * (e false + d false * t false)) := by
      have h7 := mul_le_mul_of_nonneg_left (add_le_add h4 h5)
        (mul_nonneg Real.pi_pos.le hD.le)
      have h8 := mul_nonneg (ht0 false) (h true).1.le
      have h9 := mul_nonneg (ht0 true) (h false).1.le
      have h10 := mul_nonneg Real.pi_pos.le (add_nonneg h8 h9)
      linarith
    have h7 := mul_le_mul_of_nonneg_right hT (add_nonneg (ht0 false) (ht0 true))
    have h8 : |K| ≤ |K| * (t false + t true) :=
      le_mul_of_one_le_right (abs_nonneg K) (by linarith [ht false, ht0 true])
    rw [Fintype.sum_bool]
    linarith [h3 false, h3 true, le_abs_self K]
  have hvol : volume {t : Bool → ℝ | ∀ j, T ≤ t j} = ⊤ := by
    have : {t : Bool → ℝ | ∀ j, T ≤ t j} = Set.univ.pi fun _ => Set.Ici T := by
      ext t
      simp
    rw [this, volume_pi_pi]
    simp
  exact (hi.measure_norm_ge_lt_top one_pos).ne
    (top_le_iff.1 (hvol.symm.trans_le (measure_mono fun t ht => key t ht)))

end Supplements.StateIntegral

end
