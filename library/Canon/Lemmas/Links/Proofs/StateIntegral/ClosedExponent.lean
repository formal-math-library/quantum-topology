import Canon.Lemmas.StateIntegral.PhiContinuation
import Canon.Published.StateIntegral.EvaluationExponent

/-!
# The two exponents of the quantum dilogarithm at a rational point

Let `b = √(M / N)` for positive integers `M` and `N`. The closed form of Faddeev's quantum
dilogarithm `Φ_b` is the exponential of a combination of a dilogarithm and logarithms. It is written
twice: `StateIntegral.closedExponent` is the exponent for the right half-plane and
`Published.StateIntegral.evaluationExponent` that for the left half-plane. The inversion relation
`Φ_b(u) Φ_b(-u) = exp (πi (b ^ 2 + b ^ (-2)) / 12 + πi u ^ 2)` exchanges the two.

## Main results

* `Published.Links.ClosedExponent.closedExponent_eq`: each exponent in terms of the other.
-/

open Complex StateIntegral
open scoped Real

namespace Published.Links.ClosedExponent

/-- The root variable at `πi (M + N) - z` is `exp (z / M)`. -/
theorem rootVar_sub {M : ℕ} (hM : 0 < M) (N : ℕ) (z : ℂ) :
    rootVar M N (π * I * (M + N) - z) = exp (z / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [rootVar, neg_mul, ← exp_add, ← neg_one_mul, ← exp_pi_mul_I, ← exp_add]
  congr 1
  field_simp
  ring

/-- For positive integers `M` and `N` and every `x`, the exponent `StateIntegral.closedExponent` at
`x` and the exponent `Published.StateIntegral.evaluationExponent` at `πi (M + N) - x` add up to
`πi (M ^ 2 + N ^ 2) / (12MN) + ix ^ 2 / (4πMN)`. In the variable `u = x / (2π√(MN))` of the quantum
dilogarithm the first exponent belongs to the point `u`, the second to the point `-u`, and the sum
is the exponent of the inversion relation. -/
theorem closedExponent_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (x : ℂ) :
    closedExponent M N x =
      π * I * (M ^ 2 + N ^ 2) / (12 * M * N) + I * x ^ 2 / (4 * π * M * N) -
        Published.StateIntegral.evaluationExponent M N (π * I * (M + N) - x) := by
  obtain ⟨z, rfl⟩ : ∃ z, x = π * I * (M + N) - z := ⟨π * I * (M + N) - x, by ring⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hdual : dualVar M N (π * I * (M + N) - z) = exp z := by
    rw [← rootVar_pow N hM, rootVar_sub hM, ← exp_nat_mul, mul_div_cancel₀ _ hM']
  have hroot : rootVar N M (π * I * (M + N) - z) = exp (z / N) := by
    rw [add_comm (M : ℂ), rootVar_sub hN]
  have e : I * z / (2 * π * M * N) = -((M : ℂ) + N) / (2 * M * N) -
      I * (π * I * (M + N) - z) / (2 * π * M * N) := by
    field_simp
    linear_combination (π : ℂ) * (M + N) * I_sq
  simp only [closedExponent, StateIntegral.evaluationExponent, hdual, rootVar_sub hM, hroot,
    sub_sub_cancel, mul_comm (log (1 - _ ^ _ * _)), e]
  ring

end Published.Links.ClosedExponent
