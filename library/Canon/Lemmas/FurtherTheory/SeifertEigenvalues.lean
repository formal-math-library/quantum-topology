/-
The contribution of the trivial connection of a Seifert manifold as an integral over eigenvalues.
-/
import Canon.Lemmas.FurtherTheory.SeifertWeightFunction

/-!
# The contribution of the trivial connection in eigenvalues

The substitution `β ↦ 2πi β / l` turns the surgery sum's summand into the eigenvalue integrand of
Mariño's final display.  So the contribution of the trivial connection of a Seifert manifold is the
prefactor times the integral of this integrand at `t = 0`.

## Main results

* `FurtherTheory.seifertEigenvalueIntegrand_eq_summand`: the integrand in the old variables.
* `FurtherTheory.seifertTrivialContribution_eq_eigenvalues`: **the final display at `t = 0`.**
-/

noncomputable section

open Finset MeasureTheory
open scoped Real

namespace FurtherTheory

open ChernSimons UnitaryPlumbing

variable {n N : ℕ}

/-- In the variables `β = 2πi x / l` the eigenvalue integrand of `t` is the summand of the surgery
sum times `exp (-2πi t · x)` and the constant of each positive root. -/
theorem seifertEigenvalueIntegrand_eq_summand (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : 0 < k + N) (t : Fin N → ℤ) (x : Fin N → ℂ) :
    seifertEigenvalueIntegrand p
        ((∏ m, p m : ℕ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (seifertH p q : ℂ)) (k + N) t
        (fun i => 2 * π * Complex.I / ((k + N : ℕ) : ℂ) * x i) =
      ((-1) ^ n / (2 * Complex.I) ^ ((n : ℤ) - 2)) ^ (∑ i : Fin N, (Ioi i).card) *
        Complex.exp (-(2 * π * Complex.I) * ∑ i, (t i : ℂ) * x i) *
        seifertSurgerySummand k p q x := by
  set L : ℂ := ((k + N : ℕ) : ℂ) with hLdef
  have hL : L ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  rw [seifertEigenvalueIntegrand, seifertSurgerySummand, ← hLdef,
    mul_assoc _ (Complex.exp _) (_ * _), ← mul_assoc (Complex.exp _) (Complex.exp _),
    ← Complex.exp_add, mul_left_comm]
  congr 1
  · congr 1
    simp only [mul_pow, ← mul_sum, mul_left_comm _ (2 * (π : ℂ) * Complex.I / L)]
    set c : ℂ := 2 * π * Complex.I / L with hc
    have hc0 : c * c * c⁻¹ = c := mul_self_mul_inv c
    have hcL : c * L = 2 * π * Complex.I := by rw [hc, div_mul_cancel₀ _ hL]
    simp only [div_eq_mul_inv, mul_inv, inv_inv] at hc ⊢
    linear_combination
      (-(((∑ i, x i ^ 2) * (seifertH p q : ℂ)) * ((∏ m, p m : ℕ) : ℂ)⁻¹) / 2) * hc0 -
      (∑ i, (t i : ℂ) * x i) * hcL +
      (-(((∑ i, x i ^ 2) * (seifertH p q : ℂ)) * ((∏ m, p m : ℕ) : ℂ)⁻¹) / 2) * hc
  · rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have key : ∀ c : ℂ, Complex.sinh ((2 * π * Complex.I / L * x i - 2 * π * Complex.I / L * x j) /
        (2 * c)) = Complex.sin (π * (x i - x j) / (L * c)) * Complex.I := fun c => by
      rw [← Complex.sinh_mul_I]
      congr 1
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have h1 := key 1
    simp only [mul_one] at h1
    simp only [key, h1]
    rw [prod_congr rfl fun m _ => show (2 : ℂ) * (Complex.sin (π * (x i - x j) / (L * (p m : ℂ))) *
        Complex.I) =
        -1 * (-2 * Complex.I * Complex.sin (π * (x i - x j) / (L * (p m : ℂ)))) by ring,
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      show (2 : ℂ) * (Complex.sin (π * (x i - x j) / L) * Complex.I) =
        2 * Complex.I * Complex.sin (π * (x i - x j) / L) by ring, mul_zpow, mul_div_mul_comm]

/-- **The final display at `t = 0`.**  The contribution of the trivial connection is the prefactor
times the integral of the eigenvalue integrand, a Gaussian times a quotient of products of
hyperbolic sines, over the image of the line under `β ↦ 2πi β / l`. -/
theorem seifertTrivialContribution_eq_eigenvalues (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : 0 < k + N) (hp : ∀ m, p m ≠ 0) (ω : ℂ) :
    seifertTrivialContribution N k p q ω = seifertSurgeryPrefactor N k p q *
      rotatedContourIntegral (Complex.I * ω)
        (seifertEigenvalueIntegrand p
          ((∏ m, p m : ℕ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (seifertH p q : ℂ))
          (k + N) (0 : Fin N → ℤ)) := by
  set G := seifertEigenvalueIntegrand (N := N) p
    ((∏ m, p m : ℕ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (seifertH p q : ℂ)) (k + N) 0
  have hc : (0 : ℝ) < 2 * π / (k + N : ℕ) := by
    have : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.2 hl
    positivity
  have hC : ((-1 : ℂ) ^ n / (2 * Complex.I) ^ ((n : ℤ) - 2)) =
      (Complex.I / 2) ^ ((n : ℤ) - 2) := by
    rw [show (-1 : ℂ) ^ n = (-1 : ℂ) ^ ((n : ℤ) - 2) by
        rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num,
      ← div_zpow]
    congr 1
    field_simp
    linear_combination -Complex.I_sq
  have key : ∀ v : Fin N → ℝ, G (fun i => Complex.I * ω * (((2 * π / (k + N : ℕ)) * v i : ℝ) : ℂ)) =
      (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
        seifertSurgerySummand k p q (fun i => ω * (v i : ℂ)) := fun v => by
    rw [show (fun i => Complex.I * ω * (((2 * π / (k + N : ℕ)) * v i : ℝ) : ℂ)) =
      fun i => 2 * π * Complex.I / ((k + N : ℕ) : ℂ) * (ω * (v i : ℂ)) from
        funext fun i => by push_cast; ring]
    simp only [G]
    rw [seifertEigenvalueIntegrand_eq_summand k p q hl 0, hC, sum_card_Ioi, zpow_mul, zpow_natCast]
    simp
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin N → ℝ))
    (fun u => G fun i => Complex.I * ω * (u i : ℂ)) (2 * π / (k + N : ℕ)) (hR := hc.le)
  simp only [Pi.smul_apply, smul_eq_mul, key, integral_const_mul, Module.finrank_fin_fun,
    Complex.real_smul] at h
  rw [seifertTrivialContribution_eq_summand k p q hp, rotatedContourIntegral,
    rotatedContourIntegral]
  generalize ((Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ))) = z at h ⊢
  generalize (∫ u : Fin N → ℝ, G fun i => Complex.I * ω * (u i : ℂ)) = J at h ⊢
  generalize (∫ u : Fin N → ℝ, seifertSurgerySummand k p q fun i => ω * (u i : ℂ)) = K at h ⊢
  have hne : ((2 * π / (k + N : ℕ) : ℝ) : ℂ) ^ N ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 hc.ne')
  rw [Complex.ofReal_inv, Complex.ofReal_pow, eq_inv_mul_iff_mul_eq₀ hne] at h
  rw [← h]
  push_cast
  simp only [div_pow, mul_pow]
  ring

end FurtherTheory
