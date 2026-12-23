import Canon.Lemmas.FusionMat.FibonacciConjugate

/-!
# Galois conjugation of the Fibonacci parameters

Let `σ` be a ring endomorphism of `ℂ` with `σ √5 = -√5` and `ζ = e^{πi/5}`.

* `FSymbol.Fibonacci.sigma_zeta`: `σ ζ` is `ζ³` or `ζ⁷`.
* `FSymbol.Fibonacci.sigma_zeta_pow_four`: the conjugate twist `σ ζ⁴` is `e^{2πi/5}` or
  `e^{-2πi/5}`.
* `FSymbol.Fibonacci.sigma_invPhi`, `inv_sigma_invPhi`: `σ (φ - 1) = -φ`, of inverse
  `(1 - √5)/2`, a negative number.
-/

open Complex

namespace FSymbol.Fibonacci

/-- The roots of the tenth cyclotomic polynomial over the complex numbers. -/
theorem eq_zeta_pow_of_cyclotomic {w : ℂ} (hw : w ^ 4 - w ^ 3 + w ^ 2 - w + 1 = 0) :
    w = zeta ∨ w = zeta ^ 3 ∨ w = zeta ^ 7 ∨ w = zeta ^ 9 := by
  have h := zeta_cyclotomic
  have h5 := zeta_pow_five
  have key : (w - zeta) * (w - zeta ^ 3) * (w - zeta ^ 7) * (w - zeta ^ 9) =
      w ^ 4 - w ^ 3 + w ^ 2 - w + 1 := by
    grind
  rw [← key] at hw
  rcases mul_eq_zero.1 hw with hw | hw
  · rcases mul_eq_zero.1 hw with hw | hw
    · rcases mul_eq_zero.1 hw with hw | hw
      · exact Or.inl (sub_eq_zero.1 hw)
      · exact Or.inr (Or.inl (sub_eq_zero.1 hw))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 hw)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.1 hw)))

/-- The square root of five is twice the inverse golden ratio plus one. -/
theorem sqrt_five_eq : ((√5 : ℝ) : ℂ) = 2 * (zeta - zeta ^ 4 - 1) + 1 := by
  rw [zeta_invPhi, Real.cos_pi_div_five]
  push_cast
  ring

variable {σ : ℂ →+* ℂ} (hσ : σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ))

include hσ in
/-- A field endomorphism that changes the sign of `√5` sends `ζ` to `ζ³` or `ζ⁷`. -/
theorem sigma_zeta : σ zeta = zeta ^ 3 ∨ σ zeta = zeta ^ 7 := by
  have hw : σ zeta ^ 4 - σ zeta ^ 3 + σ zeta ^ 2 - σ zeta + 1 = 0 := by
    simpa using congrArg σ zeta_cyclotomic
  have h5 := zeta_pow_five
  have hne : ((√5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  have himg : σ ((√5 : ℝ) : ℂ) = 2 * (σ zeta - σ zeta ^ 4 - 1) + 1 := by
    rw [sqrt_five_eq, map_add, map_mul, map_ofNat, map_sub, map_sub, map_pow, map_one]
  have hs := sqrt_five_eq
  rcases eq_zeta_pow_of_cyclotomic hw with h | h | h | h
  · exfalso
    rw [h] at himg
    exact hne (by linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * hσ - (1 / 2 : ℂ) * himg)
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    rw [h] at himg
    apply hne
    linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * hσ - (1 / 2 : ℂ) * himg +
      (zeta ^ 31 - zeta ^ 26 + zeta ^ 21 - zeta ^ 16 + zeta ^ 11 - zeta ^ 6 - zeta ^ 4 + zeta) * h5

include hσ in
/-- The conjugate of the twist `e^{4πi/5}` is `e^{2πi/5}` or `e^{-2πi/5}`. -/
theorem sigma_zeta_pow_four :
    σ (zeta ^ 4) = exp (2 * Real.pi * I / 5) ∨ σ (zeta ^ 4) = exp (-(2 * Real.pi * I / 5)) := by
  have h5 := zeta_pow_five
  have h2 : zeta ^ 2 = exp (2 * Real.pi * I / 5) := by
    rw [zeta, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h8 : zeta ^ 8 = exp (-(2 * Real.pi * I / 5)) := by
    rw [exp_neg, ← h2]
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination (zeta ^ 5 - 1) * h5
  rw [map_pow]
  rcases sigma_zeta hσ with h | h <;> rw [h, ← pow_mul]
  · left
    rw [← h2]
    linear_combination (zeta ^ 7 - zeta ^ 2) * h5
  · right
    rw [← h8]
    linear_combination (zeta ^ 23 - zeta ^ 18 + zeta ^ 13 - zeta ^ 8) * h5

include hσ in
/-- The conjugate of the parameter `φ - 1` is `-φ`. -/
theorem sigma_invPhi : σ (zeta - zeta ^ 4 - 1) = ((-Real.goldenRatio : ℝ) : ℂ) := by
  have h : σ ((√5 : ℝ) : ℂ) = 2 * σ (zeta - zeta ^ 4 - 1) + 1 := by
    rw [sqrt_five_eq, map_add, map_mul, map_ofNat, map_one]
  rw [Real.goldenRatio]
  push_cast
  linear_combination (1 / 2 : ℂ) * hσ - (1 / 2 : ℂ) * h

include hσ in
/-- The conjugate dimension of `τ` is `(1 - √5)/2`. -/
theorem inv_sigma_invPhi :
    (σ (zeta - zeta ^ 4 - 1))⁻¹ = (((1 - √5) / 2 : ℝ) : ℂ) := by
  rw [sigma_invPhi hσ, ← Complex.ofReal_inv]
  congr 1
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Real.goldenRatio]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- The conjugate dimension of `τ` is negative. -/
theorem one_sub_sqrt_five_div_two_neg : (1 - √5) / 2 < 0 := by
  have : 1 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

end FSymbol.Fibonacci
