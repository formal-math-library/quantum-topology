import Canon.Lemmas.KZAssociator.Eval

/-!
# Conjugation with values of the Knizhnik–Zamolodchikov associator

The first coefficients of `Φ⁻¹ E Φ`, for a power series `E` over a complex algebra and the value `Φ`
of the associator at two elements of the algebra.
-/

open PowerSeries

namespace KZAssociator

variable {A : Type*} [Ring A]

/-- The coefficients of degree at most two of a product of power series. -/
private theorem coeff_mul_low (x y : A⟦X⟧) : coeff 0 (x * y) = coeff 0 x * coeff 0 y ∧
    coeff 1 (x * y) = coeff 0 x * coeff 1 y + coeff 1 x * coeff 0 y ∧
    coeff 2 (x * y) = coeff 0 x * coeff 2 y + coeff 1 x * coeff 1 y + coeff 2 x * coeff 0 y := by
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]

variable [Algebra ℂ A] (a b : A) (E : A⟦X⟧)

/-- The inverse of the value at `a` and `b` is the value at `b` and `a`. -/
theorem inverse_eval_phi : Ring.inverse (Associator.eval KZ.phi a b) = Associator.eval KZ.phi b a :=
  Ring.inverse_unit ⟨_, _, eval_phi_swap_mul b a, eval_phi_swap_mul a b⟩

/-- Conjugation does not change the constant term. -/
theorem coeff_zero_conj_eval_phi :
    coeff 0 (Ring.inverse (Associator.eval KZ.phi a b) * E * Associator.eval KZ.phi a b) = coeff 0 E := by
  simp only [inverse_eval_phi, coeff_mul_low, coeff_zero_eval_phi, one_mul, mul_one]

/-- Conjugation does not change the term of degree one. -/
theorem coeff_one_conj_eval_phi :
    coeff 1 (Ring.inverse (Associator.eval KZ.phi a b) * E * Associator.eval KZ.phi a b) = coeff 1 E := by
  simp only [inverse_eval_phi, coeff_mul_low, coeff_zero_eval_phi, coeff_one_eval_phi, one_mul, mul_one,
    zero_mul, mul_zero, add_zero, zero_add]

/-- Conjugation changes the term of degree two by `ζ(2) ([a, b] e - e [a, b])`, for the constant
term `e`. -/
theorem coeff_two_conj_eval_phi :
    coeff 2 (Ring.inverse (Associator.eval KZ.phi a b) * E * Associator.eval KZ.phi a b) =
      coeff 2 E + ((Real.pi ^ 2 / 6 : ℝ) : ℂ) •
        ((a * b - b * a) * coeff 0 E - coeff 0 E * (a * b - b * a)) := by
  simp only [inverse_eval_phi, coeff_mul_low, coeff_zero_eval_phi, coeff_one_eval_phi, coeff_two_eval_phi,
    one_mul, mul_one, zero_mul, mul_zero, add_zero]
  rw [← neg_sub (a * b) (b * a)]
  generalize a * b - b * a = c
  simp [smul_sub]
  abel

end KZAssociator
