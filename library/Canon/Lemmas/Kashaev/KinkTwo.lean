/-
Entries of the operators of the kinks on two strands, for `N = 2`.
-/
import Canon.Kashaev.Invariant
import Canon.Lemmas.Kashaev.Two
import Canon.Lemmas.YangBaxter.OneTangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Kinks on two strands for `N = 2`

For `N = 2` the number `s` is `i`, and the operators on `ℂ²` that the words `σ₀` and `σ₀⁻¹` on
two strands leave on the first strand, when the second is closed through `μ_K`, have the entry
`-i` in the corner: both words are read with Kashaev's R-matrix in the place of the letter,
whatever the other matrix is.

* `Kashaev.KinkTwo.oneTangle_pos_kink_apply`, `oneTangle_neg_kink_apply`: the two entries.
* `Kashaev.KinkTwo.oneTangle_lower_pos_kink_apply`, `oneTangle_neg_mu_pos_kink_apply`: entries
  of the operator of `σ₀` when `μ_K` is replaced by its part below the diagonal, or by `-μ_K`.
-/

namespace Kashaev

namespace KinkTwo

open Complex YangBaxter

/-- For `N = 2` the number `s` is the imaginary unit. -/
theorem s_eq : s 2 = I := by
  rw [s, Nat.cast_ofNat, exp_pi_mul_I_div_two]

/-- Kashaev's R-matrix for `N = 2`: the coefficient of `e₀ ⊗ e₀` in the image of `e₀ ⊗ e₁` is
`1`. -/
theorem rMatrix_zero_zero_zero_one : rMatrix 2 (0, 0) (0, 1) = 1 := by
  have h : s 2 ^ 2 = -1 := by rw [s_eq, I_sq]
  simp [rMatrix, rEntry, res, pochhammer, h]
  norm_num

/-- Kashaev's R-matrix for `N = 2`: the coefficient of `e₀ ⊗ e₁` in the image of `e₀ ⊗ e₀` is
`0`. -/
theorem rMatrix_zero_one_zero_zero : rMatrix 2 (0, 1) (0, 0) = 0 := by
  simp [rMatrix, rEntry, res]

/-- The entries of `μ_K` for `N = 2`. -/
theorem mu_apply (i j : Fin 2) : mu 2 i j = if i = j then 0 else -I := by
  fin_cases i <;> fin_cases j <;> simp [mu, s_eq]

/-- The positive kink: the corner entry of the operator of `σ₀` on two strands is `-i`. -/
theorem oneTangle_pos_kink_apply (R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    oneTangle (rMatrix 2) R' (mu 2) 2 [(0, true)] 0 0 = -I := by
  rw [oneTangle_two]
  simp [Fin.sum_univ_two, mu_apply, rMatrix_zero_zero_zero_one, rMatrix_zero_one_zero_zero]

/-- The negative kink read with Kashaev's R-matrix in the place of the inverse: the corner
entry of the operator of `σ₀⁻¹` on two strands is `-i`. -/
theorem oneTangle_neg_kink_apply (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    oneTangle R (rMatrix 2) (mu 2) 2 [(0, false)] 0 0 = -I := by
  rw [oneTangle_two]
  simp [Fin.sum_univ_two, mu_apply, rMatrix_zero_zero_zero_one, rMatrix_zero_one_zero_zero]

/-- Kashaev's R-matrix for `N = 2`: the coefficient of `e₁ ⊗ e₀` in the image of `e₁ ⊗ e₁` is
`0`. -/
theorem rMatrix_one_zero_one_one : rMatrix 2 (1, 0) (1, 1) = 0 := by
  simp [rMatrix, rEntry, res]

/-- The positive kink closed through `μ_K` with `δ_{i,j+1}` read in the integers, so that the
entry in row `0` and column `N - 1` is missing: the entry in row and column `1` of the operator
of `σ₀` on two strands is `0`. -/
theorem oneTangle_lower_pos_kink_apply (R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    oneTangle (rMatrix 2) R'
      (Matrix.of fun i j : Fin 2 => if (i : ℕ) = (j : ℕ) + 1 then -s 2 else 0) 2 [(0, true)]
      1 1 = 0 := by
  rw [oneTangle_two]
  simp [Fin.sum_univ_two, rMatrix_one_zero_one_one]

/-- The positive kink closed through `-μ_K`: the corner entry of the operator of `σ₀` on two
strands is `i`. -/
theorem oneTangle_neg_mu_pos_kink_apply (R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    oneTangle (rMatrix 2) R' (-mu 2) 2 [(0, true)] 0 0 = I := by
  rw [oneTangle_two]
  simp [Fin.sum_univ_two, mu_apply, rMatrix_zero_zero_zero_one, rMatrix_zero_one_zero_zero]

end KinkTwo

end Kashaev
