/-
The state integral of the figure-eight knot with its prefactor.
-/
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Prefactor
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightAngleValues
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightDatum

/-!
# The state integral of the figure-eight knot

For the datum of Dimofte and Garoufalidis the state integral with its prefactor is bilinear in the
descendants of `G⁰` and `G¹`, with the coefficients of Garoufalidis, Gu and Mariño, and for real `b`
it is their one-dimensional state integral, up to a power of `b` and of `q` and `q̃`.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.FigureEight.hasStateIntegral_pair`
* `FurtherTheorems.NeumannZagierIntegral.FigureEight.hasStateIntegral_zero`
-/

noncomputable section

open Complex

open scoped Matrix Real

namespace FurtherTheorems.NeumannZagierIntegral.FigureEight

open StateIntegral.FigureEight (frequency inv_B_mulVec pair sourceDatum)
open FigureEightDescendant (gZero gOne)

variable {b : ℂ}

/-- The prefactor for the datum of Dimofte and Garoufalidis. -/
theorem prefactor_sourceDatum (hb : b ≠ 0) : prefactor sourceDatum b =
    exp (π * I * (b ^ 2 + (b ^ 2)⁻¹ - 1) / 4) / (4 * π ^ 2 * b ^ 3) := by
  have h (x : ℝ) (hx : 0 < x) (z : ℂ) (hz : z ≠ 0) :
      (x * z) ^ (1 / 2 : ℂ) = √x * z ^ (1 / 2 : ℂ) := by
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hx' hz), log_ofReal_mul hx hz, cpow_def_of_ne_zero hz,
      add_mul, exp_add, Real.sqrt_eq_rpow, ofReal_cpow hx.le, cpow_def_of_ne_zero hx',
      ofReal_log hx.le, ofReal_div, ofReal_one, ofReal_ofNat]
  have hπ : 0 < 2 * π := by positivity
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set u : ℂ := ((√(2 * π) : ℝ) : ℂ) with hu
  have hu₂ : u ^ 2 = 2 * π := by
    rw [hu, ← ofReal_pow, Real.sq_sqrt hπ.le, ofReal_mul, ofReal_ofNat]
  have hu₀ : u ≠ 0 := fun h => by simp [h, hπ'] at hu₂
  set x : ℂ := exp (π * I / 4) with hx
  have hx₂ : x ^ 2 = I := by
    rw [hx, ← exp_nat_mul, Nat.cast_ofNat, show 2 * (π * I / 4) = π / 2 * I by ring,
      exp_pi_div_two_mul_I]
  have hx₀ : x ≠ 0 := exp_ne_zero _
  have e₁ : (2 * π : ℂ) ^ (1 / 2 : ℂ) = u := by
    have := h _ hπ 1 one_ne_zero
    rwa [one_cpow, mul_one, mul_one, ofReal_mul, ofReal_ofNat] at this
  have e₂ : (2 * π * I) ^ (1 / 2 : ℂ) = u * x := by
    have := h _ hπ I I_ne_zero
    rwa [cpow_def_of_ne_zero I_ne_zero, log_I, ofReal_mul, ofReal_ofNat,
      show π / 2 * I * (1 / 2) = π * I / 4 by ring] at this
  have e₃ : (8 * π ^ 3 / (sourceDatum.B.det : ℂ)) ^ (1 / 2 : ℂ) = u ^ 3 * I := by
    have h₁ := h _ (pow_pos hπ 3) (-1) (by simp)
    rw [cpow_def_of_ne_zero (x := -1) (by simp), log_neg_one,
      show π * I * (1 / 2) = π / 2 * I by ring, exp_pi_div_two_mul_I, pow_succ (2 * π),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hπ.le, ofReal_mul (2 * π) √_] at h₁
    rw [show sourceDatum.B.det = -1 by decide, pow_succ u, hu₂, hu]
    convert h₁ using 2
    · push_cast
      ring
    · push_cast
      rfl
  have e₄ : (fun j => (sourceDatum.f j : ℂ)) ⬝ᵥ
      ((sourceDatum.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (sourceDatum.ν j : ℂ)) = 1 := by
    rw [inv_B_mulVec ⟨rfl, rfl, rfl⟩]
    simp [dotProduct]
  have e₅ : (π * I + 2 * π * I * b ^ 2 / 2) ^ 2 / (2 * (2 * π * I * b ^ 2)) =
      π * I * (b ^ 2 + (b ^ 2)⁻¹ - 1) / 4 + (3 : ℕ) * (π * I / 4) := by
    field_simp
    ring
  simp only [prefactor, e₁, e₂, e₃, e₄, e₅, mul_one, exp_add, exp_nat_mul, Fintype.card_bool, ← hx]
  rw [show (4 : ℂ) * π ^ 2 = u ^ 4 by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu₂]; ring, ← hx₂]
  field_simp

/-- **The formula of Garoufalidis, Gu and Mariño** for the parameters `(k, 0)` and `(k', 0)`,
wherever the integral converges. -/
theorem hasStateIntegral_pair (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im) {k k' : ℤ}
    (h : |(k * b - k' / b).re| < ((b + b⁻¹) / 2).re) :
    HasStateIntegral sourceDatum b (pair k 0) (pair k' 0)
      (I / b ^ 3 *
        (b / 2 * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k' -
          b⁻¹ / 2 * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k')) := by
  have hb₀ : b ≠ 0 := fun h => by simp [h] at hb
  have := (hasStateIntegral_prefactor_mul_iff hb₀ (by decide)).2
    (StateIntegral.FigureEight.hasShapeIntegral_pair (D := sourceDatum) ⟨rfl, rfl, rfl⟩ hb hb'
      (by rwa [← StateIntegral.re_half]))
  have e : exp (π * I * (b ^ 2 + (b ^ 2)⁻¹ - 1) / 4) *
      exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) = -I := by
    rw [← exp_add, ← inv_I, ← congrArg Inv.inv exp_pi_div_two_mul_I, ← exp_neg]
    ring_nf
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  convert this using 1
  rw [prefactor_sourceDatum hb₀]
  generalize exp (π * I * (b ^ 2 + (b ^ 2)⁻¹ - 1) / 4) = x at e ⊢
  generalize exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) = y at e ⊢
  generalize gZero _ k = g₀, gOne _ k = g₁, gZero _ k' = h₀, gOne _ k' = h₁
  field_simp
  linear_combination 4 * (b ^ 2 * g₁ * h₀ - g₀ * h₁) * e

/-- **The state integral at real `b`** is the one-dimensional one for `(A, B) = (1, 2)`. -/
theorem hasStateIntegral_zero {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (hε' : ε < (b + b⁻¹) / 2) :
    HasStateIntegral sourceDatum b 0 0
      (-exp (-(π * I * (b ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)) / b ^ 3 * StateIntegral.value 1 2 b ε) := by
  have hb₀ : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have := (hasStateIntegral_prefactor_mul_iff hb₀ (by decide)).2
    (StateIntegral.FigureEight.hasShapeIntegral_zero (D := sourceDatum) ⟨rfl, rfl, rfl⟩ hb hε hε')
  have e : exp (π * I * (b ^ 2 + ((b : ℂ) ^ 2)⁻¹ - 1) / 4) *
      exp (-(π * (4 * (b ^ 2 + ((b : ℂ) ^ 2)⁻¹) + 9) / 12 * I)) =
        -exp (-(π * I * (b ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)) := by
    rw [← exp_add, ← exp_sub_pi_mul_I]
    ring_nf
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  convert this using 1
  rw [prefactor_sourceDatum hb₀, ← e]
  field_simp

end FurtherTheorems.NeumannZagierIntegral.FigureEight

end
