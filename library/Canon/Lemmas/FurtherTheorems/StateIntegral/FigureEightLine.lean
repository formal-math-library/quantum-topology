/-
The one-dimensional state integral of the figure-eight knot as the residue at a double pole.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.DoublePole
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightMatrices
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightRays

/-!
# The integral over a line as the residue at a double pole

On the two rays the integrand of the state integral of the figure-eight knot is a product of a
function with the period `1` and one with the period `b²`.  So the integral over a line is one
around the parallelogram of the two periods.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.integral_lineIntegrand_eq`: the value of the integral.
-/

noncomputable section

open Complex MeasureTheory Set

open scoped Real

namespace FurtherTheorems.StateIntegral

section

variable {τ : ℂ} (hτ : 0 < τ.im)

include hτ

theorem theta_add_ne_zero {z : ℂ} (h : theta τ z ≠ 0) (n k : ℤ) : theta τ (z + n * τ + k) ≠ 0 := by
  rw [theta_add_int]
  intro h0
  have := theta_add_int_mul hτ z n
  rw [h0, zero_mul] at this
  exact h this.symm

/-- The first translate as a quotient of infinite products. -/
theorem term_zero_div_theta {a b : ℤ} {z : ℂ} (h : theta τ z ≠ 0) :
    term τ a b 0 z / theta τ z =
      wave ((a - b) * z) * eulerProduct τ z / eulerProduct τ (-z - b * τ) := by
  have h1 := theta_add_int_mul hτ z b
  have h2 := theta_add_ne_zero hτ h b 0
  rw [Int.cast_zero, add_zero] at h2
  have h3 : eulerProduct τ (-z - b * τ) ≠ 0 := by
    rw [show -z - b * τ = -(z + b * τ) by ring]
    exact right_ne_zero_of_mul h2
  have h4 : wave (a * z + b ^ 2 / 2 * τ) = wave ((a - b) * z) * wave (b * z + b ^ 2 * τ / 2) := by
    rw [← wave_add]
    ring_nf
  rw [div_eq_div_iff h h3, ← h1, theta, term, show -(z + b * τ) = -z - b * τ by ring]
  simp only [Int.cast_zero, add_zero, mul_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [h4]
  ring

end

namespace FigureEight

variable {b : ℂ}

theorem infProd_one (z : ℂ) (hb : b ≠ 0) : infProd 1 b (I * b⁻¹ * z) = eulerProduct (b ^ 2) z := by
  refine tprod_congr fun j => ?_
  rw [wave]
  congr 2
  field_simp

theorem infProd_neg_one (z : ℂ) (hb : b ≠ 0) :
    infProd (-1) b⁻¹ (I * b⁻¹ * z) = eulerProduct (-(b ^ 2)⁻¹) (-(-(b ^ 2)⁻¹ * z)) := by
  refine tprod_congr fun j => ?_
  rw [wave]
  congr 2
  field_simp

/-- **The integrand on the two rays** as a product of a function with the period `1` and one with
the period `b²`. -/
theorem lineIntegrand_eq_translate (hb : 0 < b.re) (him : 0 < b.im) (l m : Bool → ℤ) (M M' : ℕ)
    {τ σ w : ℂ} (hτ : τ = b ^ 2) (hσ : σ = -τ⁻¹) (h : theta τ w ≠ 0) (h' : theta σ (σ * w) ≠ 0) :
    lineIntegrand b l m (I * (-M * b + (m true - M') * b⁻¹) + w * (I * b⁻¹)) =
      wave ((m false - m true) * m true * σ) *
        (translate τ (l false) (l true) M w * translate σ (m false) (m true) M' (σ * w)) := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hτ₀ : 0 < τ.im := by
    rw [hτ, pow_two, mul_im]
    nlinarith
  have hσ₀ : 0 < σ.im := hσ ▸ im_neg_inv_pos hτ₀
  have hστ : σ * τ = -1 := by rw [hσ, neg_mul, inv_mul_cancel₀ (by simp [hτ, hb0])]
  set z : ℂ := w + (-M : ℤ) * τ + (-M' : ℤ) with hz
  have e₁ : σ * z = σ * w + (-M' : ℤ) * σ + (M : ℤ) := by
    rw [hz]
    push_cast
    linear_combination -M * hστ
  have n₁ : theta τ z ≠ 0 := theta_add_ne_zero hτ₀ h _ _
  have n₂ : theta σ (σ * z) ≠ 0 := by
    rw [e₁]
    exact theta_add_ne_zero hσ₀ h' _ _
  have t₁ : translate τ (l false) (l true) M w = wave ((l false - l true) * z) *
      eulerProduct τ z / eulerProduct τ (-z - l true * τ) := by
    rw [← term_zero_div_theta hτ₀ n₁, ← translate_add_int w (-M'), translate,
      ← term_div_theta hτ₀, hz, add_right_comm]
  have t₂ : translate σ (m false) (m true) M' (σ * w) = wave ((m false - m true) * (σ * z)) *
      eulerProduct σ (σ * z) / eulerProduct σ (-(σ * z) - m true * σ) := by
    rw [← term_zero_div_theta hσ₀ n₂, ← translate_add_int (σ * w) M, translate,
      ← term_div_theta hσ₀, e₁, add_right_comm]
  have x₁ : I * (-M * b + (m true - M') * b⁻¹) + w * (I * b⁻¹) = I * b⁻¹ * (z + m true) := by
    rw [hz, hτ]
    push_cast
    field_simp
    ring
  have x₂ : -(I * b⁻¹ * (z + m true)) - I * frequency b (l true) (m true) =
      I * b⁻¹ * (-z - l true * τ) := by
    rw [frequency, hτ]
    field_simp
    ring
  have hσ' : -(b ^ 2)⁻¹ = σ := by rw [hσ, hτ]
  have q₁ : infProd 1 b (I * b⁻¹ * (z + m true)) = eulerProduct τ z := by
    rw [infProd_one _ hb0, ← hτ, eulerProduct_add_int]
  have q₂ : infProd (-1) b⁻¹ (I * b⁻¹ * (z + m true)) =
      eulerProduct σ (-(σ * z) - m true * σ) := by
    rw [infProd_neg_one _ hb0, hσ']
    ring_nf
  have q₃ : infProd 1 b (I * b⁻¹ * (-z - l true * τ)) = eulerProduct τ (-z - l true * τ) := by
    rw [infProd_one _ hb0, ← hτ]
  have q₄ : infProd (-1) b⁻¹ (I * b⁻¹ * (-z - l true * τ)) = eulerProduct σ (σ * z) := by
    rw [infProd_neg_one _ hb0, hσ', ← eulerProduct_add_int (σ * z) (-l true)]
    congr 1
    push_cast
    linear_combination l true * hστ
  have q₅ : exp (2 * π * (frequency b (l false) (m false) - frequency b (l true) (m true)) *
      (I * b⁻¹ * (z + m true))) = wave ((m false - m true) * m true * σ) *
        (wave ((l false - l true) * z) * wave ((m false - m true) * (σ * z))) := by
    rw [← wave_add, ← wave_add, ← mul_one (wave _),
      ← wave_intCast ((l false - l true) * m true), ← wave_add, wave, ← hσ', frequency, frequency]
    congr 1
    push_cast
    field_simp
    ring
  have n₃ := theta_add_ne_zero hτ₀ n₁ (l true) 0
  have n₄ := theta_add_ne_zero hσ₀ n₂ (m true) 0
  rw [Int.cast_zero, add_zero, theta, neg_add'] at n₃ n₄
  rw [x₁, lineIntegrand_eq_infProd hb him, x₂, q₁, q₂, q₃, q₄, q₅, t₁, t₂]
  · ring
  · rw [x₂, q₂, q₃]
    exact mul_ne_zero (right_ne_zero_of_mul n₄) (right_ne_zero_of_mul n₃)

/-- The integral over two rays in the directions `i b` and `i / b` in terms of the sums over
translates. -/
theorem _root_.Supplements.StateIntegral.integral_rays_eq_jet (hb : 0 < b.re) (him : 0 < b.im)
    (l m : Bool → ℤ) (M M' : ℕ) {τ σ p : ℂ} (hτ : τ = b ^ 2) (hσ : σ = -τ⁻¹)
    (hp : p = I * (-M * b + (m true - M') * b⁻¹)) :
    (∫ t in Ioi (0 : ℝ), lineIntegrand b l m (p + t * (I * b⁻¹)) * (I * b⁻¹)) -
        (∫ t in Ioi (0 : ℝ), lineIntegrand b l m (p + t * (I * b)) * (I * b)) =
      I * b⁻¹ * wave ((m false - m true) * m true * σ) *
        ((jet ((1 + τ) / 2) 0 (translateSum τ (l false) (l true) M) *
            jet ((1 + σ) / 2) 1 (translateSum σ (m false) (m true) M') -
          τ * jet ((1 + τ) / 2) 1 (translateSum τ (l false) (l true) M) *
            jet ((1 + σ) / 2) 0 (translateSum σ (m false) (m true) M')) /
          (2 * eulerProduct τ ((1 + τ) / 2) ^ 2 * eulerProduct σ ((1 + σ) / 2) ^ 2)) := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hτ₀ : 0 < τ.im := by
    rw [hτ, pow_two, mul_im]
    nlinarith
  have hσ₀ : 0 < σ.im := hσ ▸ im_neg_inv_pos hτ₀
  have hστ : σ * τ = -1 := by rw [hσ, neg_mul, inv_mul_cancel₀ (by simp [hτ, hb0])]
  have r₁ (t : ℝ) := lineIntegrand_eq_translate hb him l m M M' hτ hσ (theta_ofReal_ne_zero hτ₀ t)
    (by rw [mul_comm]; exact theta_mul_ne_zero hσ₀ t)
  have r₂ (t : ℝ) := lineIntegrand_eq_translate hb him l m M M' hτ hσ (theta_mul_ne_zero hτ₀ t) (by
    rw [show σ * (t * τ) = (-t : ℝ) by push_cast; linear_combination t * hστ]
    exact theta_ofReal_ne_zero hσ₀ (-t))
  have e (t : ℝ) : t * (I * b) = t * τ * (I * b⁻¹) := by
    rw [hτ]
    field_simp
  rw [hp, hσ, ← boundaryIntegral_quotientSum hτ₀, ← integral_rays_eq hτ₀, ← hσ]
  simp only [e, r₁, r₂, integral_mul_const, integral_const_mul]
  rw [hτ]
  field_simp

/-- The integral over the line in terms of the sums over translates. -/
theorem exists_integral_lineIntegrand_eq (hb : 0 < b.re) (him : 0 < b.im) {l m : Bool → ℤ} {y : ℝ}
    (h₁ : -(frequency b (l false) (m false)).re < y)
    (h₂ : (frequency b (l false) (m false) - frequency b (l true) (m true)).re < y)
    (h₃ : y < ((b + b⁻¹) / 2).re) (h₄ : y < ((b + b⁻¹) / 2 - frequency b (l true) (m true)).re)
    {τ σ : ℂ} (hτ : τ = b ^ 2) (hσ : σ = -τ⁻¹) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ M' ≥ N, ∫ t : ℝ, lineIntegrand b l m (t + y * I) =
      I * b⁻¹ * wave ((m false - m true) * m true * σ) *
        ((jet ((1 + τ) / 2) 0 (translateSum τ (l false) (l true) M) *
            jet ((1 + σ) / 2) 1 (translateSum σ (m false) (m true) M') -
          τ * jet ((1 + τ) / 2) 1 (translateSum τ (l false) (l true) M) *
            jet ((1 + σ) / 2) 0 (translateSum σ (m false) (m true) M')) /
          (2 * eulerProduct τ ((1 + τ) / 2) ^ 2 * eulerProduct σ ((1 + σ) / 2) ^ 2)) :=
  (exists_integral_line_eq_rays hb him h₁ h₂ h₃ h₄).imp fun _ hN M hM M' hM' =>
    (hN M hM M' hM' _ rfl).trans
      (Supplements.StateIntegral.integral_rays_eq_jet hb him l m M M' hτ hσ rfl)

/-- **The value of an integral over two rays**, the same for all large `M` and `M'`, in terms of the
coefficients of the sums over translates. -/
theorem _root_.Supplements.StateIntegral.mul_eq_of_rays (hb : 0 < b.re) (him : 0 < b.im)
    {l m : Bool → ℤ} {J τ σ : ℂ} (hτ : τ = b ^ 2) (hσ : σ = -τ⁻¹)
    (hJ : ∃ N : ℕ, ∀ M ≥ N, ∀ M' ≥ N, ∀ p, p = I * (-M * b + (m true - M') * b⁻¹) →
      J = (∫ t in Ioi (0 : ℝ), lineIntegrand b l m (p + t * (I * b⁻¹)) * (I * b⁻¹)) -
        ∫ t in Ioi (0 : ℝ), lineIntegrand b l m (p + t * (I * b)) * (I * b)) {w w' : Fin 2 → ℂ}
    (hw : ∀ i, ∃ N : ℕ, ∀ M ≥ N, jet ((1 + τ) / 2) i (translateSum τ (l false) (l true) M) =
      weight τ (l false) (l true) * eulerProduct τ ((1 + τ) / 2) ^ 2 * w i)
    (hw' : ∀ i, ∃ N : ℕ, ∀ M ≥ N, jet ((1 + σ) / 2) i (translateSum σ (m false) (m true) M) =
      weight σ (m false) (m true) * eulerProduct σ ((1 + σ) / 2) ^ 2 * w' i) :
    4 * π ^ 2 * exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) *
      frequency b (l false) (m false) + frequency b (l true) (m true) ^ 2))) * J =
      2 * π ^ 2 * exp (-(π * I / 4)) * (wave (-τ / 8) * wave (σ / 8) *
        wave σ ^ (m false * m true) * (b⁻¹ * w 0 * w' 1 - b * w 1 * w' 0)) := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hτ₀ : 0 < τ.im := by
    rw [hτ, pow_two, mul_im]
    nlinarith
  have hσ₀ : 0 < σ.im := hσ ▸ im_neg_inv_pos hτ₀
  obtain ⟨N, hN⟩ := hJ
  choose n hn using hw
  choose n' hn' using hw'
  set M := max N (max (max (n 0) (n 1)) (max (n' 0) (n' 1))) with hM
  rw [hN M (by lia) M (by lia) _ rfl,
    Supplements.StateIntegral.integral_rays_eq_jet hb him l m M M hτ hσ rfl, hn 0 M (by lia),
    hn 1 M (by lia), hn' 0 M (by lia), hn' 1 M (by lia)]
  have key : exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) *
      frequency b (l false) (m false) + frequency b (l true) (m true) ^ 2))) *
        (I * wave ((m false - m true) * m true * σ) *
          (weight τ (l false) (l true) * weight σ (m false) (m true))) =
      exp (-(π * I / 4)) * (wave (-τ / 8) * wave (σ / 8) * wave σ ^ (m false * m true)) := by
    have e₁ (S : ℂ) : exp (-(π * I * S)) = wave (-(S / 2)) := by
      rw [wave]
      ring_nf
    have e₂ : exp (-(π * I / 4)) = wave (-(1 / 8)) := by
      rw [wave]
      ring_nf
    have e₃ : I = wave (1 / 4) := by
      rw [wave, show 2 * π * I * (1 / 4) = π / 2 * I by ring, exp_pi_div_two_mul_I]
    refine Eq.trans ?_ ((congrArg _ (wave_intCast (m false + l true * m true))).trans (mul_one _))
    rw [e₁, e₂, e₃, weight, weight, ← wave_int_mul]
    simp only [← wave_add]
    congr 1
    rw [hσ, hτ, frequency, frequency]
    push_cast
    field_simp
    ring
  have e₁ : b⁻¹ * τ = b := by
    rw [hτ]
    field_simp
  have e₂ (W W' P P' : ℂ) (hP : P ≠ 0) (hP' : P' ≠ 0) :
      (W * P ^ 2 * w 0 * (W' * P' ^ 2 * w' 1) - τ * (W * P ^ 2 * w 1) * (W' * P' ^ 2 * w' 0)) /
        (2 * P ^ 2 * P' ^ 2) = W * W' * (w 0 * w' 1 - τ * w 1 * w' 0) / 2 := by
    field_simp
  rw [e₂ _ _ _ _ (eulerProduct_centre_ne_zero hτ₀) (eulerProduct_centre_ne_zero hσ₀)]
  linear_combination 2 * π ^ 2 * b⁻¹ * (w 0 * w' 1 - τ * w 1 * w' 0) * key -
    2 * π ^ 2 * exp (-(π * I / 4)) * (wave (-τ / 8) * wave (σ / 8) *
      wave σ ^ (m false * m true)) * w 1 * w' 0 * e₁

/-- **The value of the integral over the line** in terms of the coefficients of the sums over
translates. -/
theorem integral_lineIntegrand_eq (hb : 0 < b.re) (him : 0 < b.im) {l m : Bool → ℤ} {y : ℝ}
    (h₁ : -(frequency b (l false) (m false)).re < y)
    (h₂ : (frequency b (l false) (m false) - frequency b (l true) (m true)).re < y)
    (h₃ : y < ((b + b⁻¹) / 2).re) (h₄ : y < ((b + b⁻¹) / 2 - frequency b (l true) (m true)).re)
    {τ σ : ℂ} (hτ : τ = b ^ 2) (hσ : σ = -τ⁻¹) {w w' : Fin 2 → ℂ}
    (hw : ∀ i, ∃ N : ℕ, ∀ M ≥ N, jet ((1 + τ) / 2) i (translateSum τ (l false) (l true) M) =
      weight τ (l false) (l true) * eulerProduct τ ((1 + τ) / 2) ^ 2 * w i)
    (hw' : ∀ i, ∃ N : ℕ, ∀ M ≥ N, jet ((1 + σ) / 2) i (translateSum σ (m false) (m true) M) =
      weight σ (m false) (m true) * eulerProduct σ ((1 + σ) / 2) ^ 2 * w' i) :
    4 * π ^ 2 * exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) *
      frequency b (l false) (m false) + frequency b (l true) (m true) ^ 2))) *
        ∫ t : ℝ, lineIntegrand b l m (t + y * I) =
      2 * π ^ 2 * exp (-(π * I / 4)) * (wave (-τ / 8) * wave (σ / 8) *
        wave σ ^ (m false * m true) * (b⁻¹ * w 0 * w' 1 - b * w 1 * w' 0)) :=
  Supplements.StateIntegral.mul_eq_of_rays hb him hτ hσ
    (exists_integral_line_eq_rays hb him h₁ h₂ h₃ h₄) hw hw'

open FigureEightDescendant (gZero gOne)

/-- The value of an integral over two rays with the parameters `l = (k, 0)` and `m = (k', 0)` is
bilinear in the series `G⁰` and `G¹` at `q` and at `q̃`. -/
theorem _root_.Supplements.StateIntegral.mul_eq_of_rays_pair (hb : 0 < b.re) (him : 0 < b.im)
    {k k' : ℤ} {J : ℂ} (hJ : ∃ N : ℕ, ∀ M ≥ N, ∀ M' ≥ N, ∀ p, p = I * (-M * b - M' * b⁻¹) →
      J = (∫ t in Ioi (0 : ℝ), lineIntegrand b (pair k 0) (pair k' 0) (p + t * (I * b⁻¹)) *
          (I * b⁻¹)) -
        ∫ t in Ioi (0 : ℝ), lineIntegrand b (pair k 0) (pair k' 0) (p + t * (I * b)) * (I * b)) :
    4 * π ^ 2 * exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) * frequency b k k'))) * J =
      2 * π ^ 2 * exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) *
        (b⁻¹ * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k' -
          b * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k') := by
  have hτ : 0 < (b ^ 2).im := by
    rw [pow_two, mul_im]
    nlinarith
  have h0 : frequency b (pair k 0 true) (pair k' 0 true) = 0 := by simp [frequency]
  have e : exp (-(2 * π * I) / b ^ 2) = wave (-(b ^ 2)⁻¹) := by
    rw [wave]
    ring_nf
  have := Supplements.StateIntegral.mul_eq_of_rays hb him (l := pair k 0) (m := pair k' 0) rfl
    rfl (hJ.imp fun _ hN M hM M' hM' p hp => hN M hM M' hM' p (by
      rw [hp, pair_true]
      push_cast
      ring))
    (fun i => ⟨0, fun M _ => jet_translateSum_zero hτ k M i⟩)
    (fun i => ⟨0, fun M _ => jet_translateSum_zero (im_neg_inv_pos hτ) k' M i⟩)
  rw [h0, zero_pow two_ne_zero, add_zero] at this
  refine this.trans ?_
  rw [e, pair_true, mul_zero, zpow_zero, mul_one, ← wave_add, wave, ← mul_assoc,
    mul_assoc _ (exp _) (exp _), ← exp_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 2
  ring_nf

/-- The value with the parameters `l = (k, 0)` and `m = (k', 0)` is bilinear in the series `G⁰` and
`G¹` at `q` and at `q̃`. -/
theorem integral_lineIntegrand_pair (hb : 0 < b.re) (him : 0 < b.im) {k k' : ℤ} {y : ℝ}
    (h₁ : -(frequency b k k').re < y) (h₂ : (frequency b k k').re < y)
    (h₃ : y < ((b + b⁻¹) / 2).re) :
    4 * π ^ 2 * exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) * frequency b k k'))) *
        ∫ t : ℝ, lineIntegrand b (pair k 0) (pair k' 0) (t + y * I) =
      2 * π ^ 2 * exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) *
        (b⁻¹ * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k' -
          b * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k') := by
  have h0 : frequency b (pair k 0 true) (pair k' 0 true) = 0 := by simp [frequency]
  refine Supplements.StateIntegral.mul_eq_of_rays_pair hb him ((exists_integral_line_eq_rays hb
    him (l := pair k 0) (m := pair k' 0) h₁ (by rwa [h0, sub_zero]) h₃ (by rwa [h0, sub_zero])).imp
      fun _ hN M hM M' hM' p hp => hN M hM M' hM' p ?_)
  rw [hp, pair_true]
  push_cast
  ring

end FigureEight

end FurtherTheorems.StateIntegral

end
