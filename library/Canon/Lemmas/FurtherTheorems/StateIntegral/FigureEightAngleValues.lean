/-
Values of the state integral of the figure-eight knot over the logarithmic shapes.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightAngles
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightIntegral

/-!
# Values of the integral over the logarithmic shapes

For the figure-eight knot and the parameters `l = (k, 0)`, `m = (k', 0)` the integral over the
logarithmic shapes is given by the descendants of `G⁰` and `G¹`, and for real `b` it is the
one-dimensional state integral.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.hasShapeIntegral_pair`
* `FurtherTheorems.StateIntegral.FigureEight.hasShapeIntegral_zero`
-/

noncomputable section

open Complex AndersenKashaev

open scoped Real

namespace FurtherTheorems.StateIntegral.FigureEight

open FigureEightDescendant (gZero gOne)

variable {D : NeumannZagierDatum Bool}

/-- The integral exists if those over all lines in the strip have one value. -/
theorem hasShapeIntegral_of_forall (hD : HasMatrices D) {b : ℂ} (hb : 0 < b.re) {k k' : ℤ}
    (h : |(frequency b k k').re| < width b / 2) {v : ℂ}
    (hv : ∀ y : ℝ, |(frequency b k k').re| < y → y < width b / 2 →
      4 * π ^ 2 * exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) * frequency b k k'))) *
        ∫ t : ℝ, lineIntegrand b (pair k 0) (pair k' 0) (t + y * I) = v) :
    HasShapeIntegral D b (pair k 0) (pair k' 0) v := by
  have h1 : frequency b (pair k 0 true) (pair k' 0 true) = 0 := by simp [frequency]
  have hw := width_pos hb
  have hπ := Real.pi_pos
  set x := (frequency b k k').re with hx
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (sub_pos.2 h)
  refine ⟨hb, by rw [hD.B]; decide, ?_, fun θ hθ => ?_⟩
  · let θ : Bool → ℝ := fun j => 2 * π / width b * (if j then max x 0 + δ / 2 else δ / 2)
    have hx₀ : max x 0 + δ < width b / 2 := by
      rcases max_cases x 0 with h2 | h2 <;> have := le_abs_self x <;> have := abs_nonneg x <;>
        linarith
    have hθ : θ ∈ strictAngles D := by
      refine (mem_strictAngles_iff hD).2 ⟨?_, ?_, ?_⟩
      · simp only [θ, Bool.false_eq_true, if_false]
        positivity
      · have := le_max_right x 0
        simp only [θ, if_true]
        positivity
      · simp only [θ, Bool.false_eq_true, if_false, if_true]
        rw [← mul_add, div_mul_eq_mul_div, div_lt_iff₀ hw]
        nlinarith
    have hy (j : Bool) : width b / 2 * (1 - θ j / π) =
        width b / 2 - if j then max x 0 + δ / 2 else δ / 2 := by
      simp only [θ]
      field_simp
    refine ⟨θ, hθ, (integral_strictAngles hD hb hθ).2.1.2 (Bool.forall_bool.2 ?_)⟩
    simp only [hy, h1, pair_false, ← hx, zero_re, Bool.false_eq_true, if_false, if_true]
    have h2 := le_max_left x 0
    have h3 := le_max_right x 0
    have h4 : max x 0 - x < width b / 2 - δ := by
      rcases max_cases x 0 with h2 | h2 <;> have := neg_abs_le x <;> have := abs_nonneg x <;>
        linarith
    constructor <;> constructor <;> linarith
  · obtain ⟨hy, hint, hv'⟩ := integral_strictAngles (l := pair k 0) (m := pair k' 0) hD hb hθ.1
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := Bool.forall_bool.1 (hint.1 hθ.2)
    obtain ⟨⟨h6, h7⟩, h8, h9⟩ := Bool.forall_bool.1 hy
    rw [pair_false, pair_false, ← hx] at h2 h3
    rw [h1, zero_re] at h4 h5
    have := hv _ (abs_lt.2 ⟨by linarith, by linarith⟩) h7
    refine (hv' hθ.2).trans (Eq.trans ?_ this)
    rw [h1, pair_false, pair_false, zero_pow two_ne_zero, add_zero]

/-- **The formula of Garoufalidis, Gu and Mariño** for the parameters `(k, 0)` and `(k', 0)`. -/
theorem hasShapeIntegral_pair (hD : HasMatrices D) {b : ℂ} (hb : 0 < b.re)
    (hb' : 0 < (b ^ 2).im) {k k' : ℤ} (h : |(frequency b k k').re| < width b / 2) :
    HasShapeIntegral D b (pair k 0) (pair k' 0)
      (2 * π ^ 2 * exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) *
        (b⁻¹ * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k' -
          b * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k')) := by
  have him : 0 < b.im := by
    rw [pow_two, mul_im] at hb'
    by_contra! h0
    nlinarith
  refine hasShapeIntegral_of_forall hD hb h fun y h1 h2 => ?_
  obtain ⟨h3, h4⟩ := abs_lt.1 h1
  exact integral_lineIntegrand_pair hb him (by linarith) h4 (by rwa [re_half])

/-- **The integral at real `b`** is the one-dimensional state integral for `(A, B) = (1, 2)`. -/
theorem hasShapeIntegral_zero (hD : HasMatrices D) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hε' : ε < (b + b⁻¹) / 2) : HasShapeIntegral D b 0 0
      (4 * π ^ 2 * exp (-(π * (4 * (b ^ 2 + ((b : ℂ) ^ 2)⁻¹) + 9) / 12 * I)) *
        StateIntegral.value 1 2 b ε) := by
  have hb₀ : 0 < (b : ℂ).re := hb
  have hb₁ : (b : ℂ) ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hb₀
  have h0 : frequency b 0 0 = 0 := by simp [frequency]
  have hw : width b / 2 = (b + b⁻¹) / 2 := by simp [width, ← ofReal_inv]
  refine hasShapeIntegral_of_forall hD hb₀ (k := 0) (k' := 0) ?_ fun y h1 h2 => ?_
  · rw [h0, zero_re, abs_zero]
    exact half_pos (width_pos hb₀)
  · rw [h0, zero_re, abs_zero] at h1
    simp only [lineIntegrand_pair hb₀, MeasureTheory.integral_const_mul]
    rw [StateIntegral.value_eq_value one_pos one_lt_two hb hε hε' h1 (hw ▸ h2), ← mul_assoc,
      mul_assoc (4 * π ^ 2 : ℂ), ← exp_add, h0]
    congr 1
    · congr 2
      field_simp
      ring
    · refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
      simp only [_root_.StateIntegral.integrand, faddeevPhiC_ofReal hb, mul_zero, zero_mul,
        add_zero]
      push_cast
      ring_nf

end FurtherTheorems.StateIntegral.FigureEight

end
