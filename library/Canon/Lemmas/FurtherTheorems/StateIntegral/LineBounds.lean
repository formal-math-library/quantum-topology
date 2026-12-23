/-
The one-dimensional integrand of the figure-eight knot: holomorphy, growth and infinite products.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FaddeevBounds
import Canon.Lemmas.FurtherTheorems.StateIntegral.LineIntegrand

/-!
# Bounds on the one-dimensional integrand of the figure-eight knot

In the coordinates `s`, `r` of the point `i (s b + r / b)` the integrand is holomorphic outside of
two quadrants, below which it behaves as `exp (2 π ω₁ x - π i x ^ 2)` and above which it behaves as
`exp (2 π (ω₁ - ω₂) x + π i x ^ 2)`.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.differentiableAt_lineIntegrand`
* `FurtherTheorems.StateIntegral.FigureEight.exists_norm_lineIntegrand_le_sub`,
  `FurtherTheorems.StateIntegral.FigureEight.exists_norm_lineIntegrand_le_add`
* `FurtherTheorems.StateIntegral.FigureEight.lineIntegrand_eq_infProd`
-/

open Complex

open scoped Real

namespace FurtherTheorems.StateIntegral.FigureEight

variable {b : ℂ}

/-- The integrand with both values of the quantum dilogarithm in the numerator. -/
theorem lineIntegrand_eq_mul (hb : 0 < b.re) (l m : Bool → ℤ) (x : ℂ) :
    lineIntegrand b l m x =
      exp (π * I * frequency b (l true) (m true) ^ 2 - π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) *
        (faddeevPhiC b x * faddeevPhiC b (x + I * frequency b (l true) (m true))) *
          exp (2 * π * frequency b (l false) (m false) * x - π * I * x ^ 2) := by
  set u := frequency b (l false) (m false) with hu
  set v := frequency b (l true) (m true) with hv
  have h : exp (2 * π * (u - v) * x) *
      exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12 + π * I * (-x - I * v) ^ 2)) =
        exp (π * I * v ^ 2 - π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) *
          exp (2 * π * u * x - π * I * x ^ 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    linear_combination (-2 * π * x * v - π * I * v ^ 2) * I_sq
  rw [lineIntegrand, ← hu, ← hv, div_eq_mul_inv, inv_faddeevPhiC hb, ← exp_add, ← exp_neg,
    show -(-x - I * v) = x + I * v by ring]
  linear_combination faddeevPhiC b x * faddeevPhiC b (x + I * v) * h

/-- The integrand with both values of the quantum dilogarithm in the denominator. -/
theorem lineIntegrand_eq_mul_inv (hb : 0 < b.re) (l m : Bool → ℤ) (x : ℂ) :
    lineIntegrand b l m x = exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) *
      ((faddeevPhiC b (-x))⁻¹ * (faddeevPhiC b (-x - I * frequency b (l true) (m true)))⁻¹) *
        exp (2 * π * (frequency b (l false) (m false) - frequency b (l true) (m true)) * x +
          π * I * x ^ 2) := by
  have h : faddeevPhiC b x = (faddeevPhiC b (-x))⁻¹ *
      (exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * exp (π * I * x ^ 2)) := by
    rw [inv_faddeevPhiC hb, neg_neg, neg_sq]
    exact (inv_mul_cancel_right₀ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) _).symm
  rw [lineIntegrand, div_eq_mul_inv, h, exp_add]
  ring

/-- The shifted point in coordinates. -/
theorem point_add (b : ℂ) (l m : ℤ) (s r : ℝ) :
    I * (s * b + r * b⁻¹) + I * frequency b l m =
      I * ((s + l : ℝ) * b + (r - m : ℝ) * b⁻¹) := by
  rw [frequency]
  push_cast
  ring

/-- The integrand is holomorphic outside of two quadrants. -/
theorem differentiableAt_lineIntegrand (hb : 0 < b.re) (him : 0 < b.im) {l m : Bool → ℤ} {s r : ℝ}
    (h : s < 1 / 2 ∨ r < 1 / 2) (h' : s < 1 / 2 - l true ∨ r < 1 / 2 + m true) :
    DifferentiableAt ℂ (lineIntegrand b l m) (I * (s * b + r * b⁻¹)) := by
  rw [funext (lineIntegrand_eq_mul hb l m)]
  have h1 := differentiableAt_faddeevPhiC hb him h
  have h2 := differentiableAt_faddeevPhiC hb him (s := s + l true) (r := r - m true)
    (by rwa [← lt_sub_iff_add_lt, sub_lt_iff_lt_add])
  rw [← point_add] at h2
  have h3 : DifferentiableAt ℂ (fun x => faddeevPhiC b (x + I * frequency b (l true) (m true)))
      (I * (s * b + r * b⁻¹)) := DifferentiableAt.comp (g := faddeevPhiC b)
    (f := fun x => x + I * frequency b (l true) (m true)) _ h2 (by fun_prop)
  fun_prop

/-- The growth of the integrand below the poles. -/
theorem exists_norm_lineIntegrand_le_sub (hb : 0 < b.re) (him : 0 < b.im) {l m : Bool → ℤ} {r₀ : ℝ}
    (h : r₀ < 1 / 2) (h' : r₀ < 1 / 2 + m true) (s₀ : ℝ) :
    ∃ C : ℝ, ∀ s r : ℝ, s₀ ≤ s → r ≤ r₀ → ∀ x, x = I * (s * b + r * b⁻¹) →
      ‖lineIntegrand b l m x‖ ≤
        C * ‖exp (2 * π * frequency b (l false) (m false) * x - π * I * x ^ 2)‖ := by
  obtain ⟨C, hC⟩ := exists_norm_faddeevPhiC_le hb him h s₀
  obtain ⟨D, hD⟩ := exists_norm_faddeevPhiC_le hb him (r₀ := r₀ - m true) (by linarith)
    (s₀ + l true)
  refine ⟨‖exp (π * I * frequency b (l true) (m true) ^ 2 -
    π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)‖ * (C * D), fun s r hs hr x hx => ?_⟩
  have hc := hC s r hs hr
  have hd := hD (s + l true) (r - m true) (by linarith) (by linarith)
  rw [← hx] at hc
  rw [← point_add, ← hx] at hd
  rw [lineIntegrand_eq_mul hb, norm_mul, norm_mul, norm_mul (faddeevPhiC b x)]
  gcongr
  exact (norm_nonneg _).trans hc

/-- The growth of the integrand above the poles. -/
theorem exists_norm_lineIntegrand_le_add (hb : 0 < b.re) (him : 0 < b.im) {l m : Bool → ℤ} {s₀ : ℝ}
    (h : s₀ < 1 / 2) (h' : s₀ < 1 / 2 - l true) (r₀ : ℝ) :
    ∃ C : ℝ, ∀ s r : ℝ, s ≤ s₀ → r₀ ≤ r → ∀ x, x = I * (s * b + r * b⁻¹) →
      ‖lineIntegrand b l m x‖ ≤
        C * ‖exp (2 * π * (frequency b (l false) (m false) - frequency b (l true) (m true)) * x +
          π * I * x ^ 2)‖ := by
  obtain ⟨C, hC⟩ := exists_norm_inv_faddeevPhiC_le hb him (s₀ := -s₀) (by linarith) (-r₀)
  obtain ⟨D, hD⟩ := exists_norm_inv_faddeevPhiC_le hb him (s₀ := -(s₀ + l true)) (by linarith)
    (-(r₀ - m true))
  refine ⟨‖exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)‖ * (C * D), fun s r hs hr x hx => ?_⟩
  have hc := hC (-s) (-r) (by linarith) (by linarith)
  have hd := hD (-(s + l true)) (-(r - m true)) (by linarith) (by linarith)
  have e1 : -x = I * ((-s : ℝ) * b + (-r : ℝ) * b⁻¹) := by
    rw [hx]
    push_cast
    ring
  have e2 : -x - I * frequency b (l true) (m true) =
      I * ((-(s + l true) : ℝ) * b + (-(r - m true) : ℝ) * b⁻¹) := by
    rw [hx, sub_eq_add_neg, ← neg_add, point_add]
    push_cast
    ring
  rw [← e1] at hc
  rw [← e2] at hd
  rw [lineIntegrand_eq_mul_inv hb, norm_mul, norm_mul, norm_mul (faddeevPhiC b (-x))⁻¹]
  gcongr
  exact (norm_nonneg _).trans hc

/-- **The integrand as a quotient of infinite products.** -/
theorem lineIntegrand_eq_infProd (hb : 0 < b.re) (him : 0 < b.im) (l m : Bool → ℤ) {x : ℂ}
    (h : infProd (-1) b⁻¹ x *
      infProd 1 b (-x - I * frequency b (l true) (m true)) ≠ 0) :
    lineIntegrand b l m x =
      exp (2 * π * (frequency b (l false) (m false) - frequency b (l true) (m true)) * x) *
        (infProd 1 b x * infProd (-1) b⁻¹ (-x - I * frequency b (l true) (m true))) /
          (infProd (-1) b⁻¹ x * infProd 1 b (-x - I * frequency b (l true) (m true))) := by
  rw [lineIntegrand, div_eq_mul_inv, inv_faddeevPhiC_eq_div hb him (right_ne_zero_of_mul h),
    faddeevPhiC_eq_div hb him (left_ne_zero_of_mul h), div_mul_div_comm, mul_div_assoc']

end FurtherTheorems.StateIntegral.FigureEight
