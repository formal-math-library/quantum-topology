/-
A value of the 6j-symbols at the level 3.
-/
import Canon.Lemmas.Checks.QuantumGroup.TetrahedralSymmetry

/-!
# The `6j`-symbols at the level `3`

The quantum integers `[1]` and `[2]` are both `1` at the level `3`.

* `Published2.AnyonModel.unitarySixJ_three`
-/

namespace Published2.AnyonModel

open QuantumGroup Checks.TetrahedralSymmetry Finset

/-- The quantum factorials at the level `3` are `1`. -/
private theorem sineFactorial_three {n : ℕ} (hn : n ≤ 2) : sineFactorial 3 n = 1 := by
  have h : Real.sin (Real.pi / (3 : ℕ)) ≠ 0 := by simp
  refine prod_eq_one fun m hm ↦ ?_
  obtain rfl | rfl : m = 0 ∨ m = 1 := by have := mem_range.1 hm; omega
  · rw [Nat.cast_zero, zero_add, mul_one, div_self h]
  · rw [← Real.sin_pi_sub, (by push_cast; ring :
      Real.pi - Real.pi * ((1 : ℕ) + 1) / (3 : ℕ) = Real.pi / (3 : ℕ)), div_self h]

/-- The symbol `{0 0 0; 1/2 1/2 1/2}` at the level `3`. -/
theorem unitarySixJ_three : unitarySixJ 3 ![0 / 2, 0 / 2, 0 / 2, 1 / 2, 1 / 2, 1 / 2] = -1 := by
  rw [unitarySixJ, racahFormula_eq]
  simp only [Matrix.cons_val]
  norm_num [face, raSum, sineFactorial_three]

end Published2.AnyonModel
