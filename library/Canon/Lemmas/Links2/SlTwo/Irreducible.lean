import Canon.Published2.SlTwo.Irreducible
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# The matrices of the irreducible representations of `sl(2)`

## Main results

* `Published2.SlTwo.irreducible_eq`: the matrix of an element of `sl(2)` in terms of the matrices of
  the standard basis.
* `Published2.SlTwo.irreducible_apply`: its entries.
* `Published2.SlTwo.binomials_mul_irreducible`, `Published2.SlTwo.eq_binomials_mul`: its matrix in
  the basis of monomials, of which the basis of the representation consists up to binomial
  coefficients.
-/

namespace Published2.SlTwo

open LieAlgebra.SpecialLinear

variable {R : Type*} [CommRing R]

/-- The matrix of an element in terms of those of `h`, `e` and `f`. -/
theorem irreducible_eq (n : ℕ) (A : sl (Fin 2) R) : irreducible n A =
    A.1 0 0 • weightMatrix R n + A.1 0 1 • raisingMatrix R n + A.1 1 0 • loweringMatrix R n :=
  rfl

/-- The entries of the matrices. -/
theorem irreducible_apply {n : ℕ} (A : sl (Fin 2) R) (i k : Fin (n + 1)) :
    irreducible n A i k =
      if i = k then (n - 2 * k) * A.1 0 0
      else if (i : ℕ) + 1 = k then (n + 1 - k) * A.1 0 1
      else if (k : ℕ) + 1 = i then (k + 1) * A.1 1 0
      else 0 := by
  simp only [irreducible_eq, weightMatrix, raisingMatrix, loweringMatrix, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hik : i = k
  · simp [hik, mul_comm]
  · split_ifs <;> first | omega | simp [mul_comm]

variable (R) in
/-- The diagonal matrix of the binomial coefficients of `n`. -/
abbrev binomials (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.diagonal fun k => (n.choose k : R)

/-- **The basis of monomials.**  The vector `vₖ` is the monomial `X ^ (n - k) Y ^ k` times the
binomial coefficient of `n` and `k`, where `X` and `Y` are the basis of the standard representation.
So these coefficients carry the representation to the matrices in the basis of monomials. -/
theorem binomials_mul_irreducible {n : ℕ} {A : sl (Fin 2) R}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : ∀ i k, M i k =
      if i = k then (n - 2 * k) * A.1 0 0
      else if (i : ℕ) + 1 = k then k * A.1 0 1
      else if (k : ℕ) + 1 = i then (n - k) * A.1 1 0
      else 0) :
    binomials R n * irreducible n A = M * binomials R n := by
  have hc (k : ℕ) (hk : k ≤ n) : (n.choose (k + 1) : R) * (k + 1) = n.choose k * (n - k) := by
    rw [← Nat.cast_sub hk]
    exact_mod_cast congrArg (Nat.cast (R := R)) (Nat.choose_succ_right_eq n k)
  ext i k
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, irreducible_apply, hM]
  split_ifs with h1 h2 h3
  · rw [h1, mul_comm]
  · have h := hc i (by omega)
    rw [h2] at h
    rw [← h2] at h ⊢
    push_cast
    linear_combination (-A.1 0 1) * h
  · have h := hc k (by omega)
    rw [← h3]
    linear_combination A.1 1 0 * h
  · simp

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- Over a field of characteristic zero the binomial coefficients are an isomorphism. -/
theorem isUnit_det_binomials (n : ℕ) : IsUnit (binomials K n).det := by
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun k _ => Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.lt_succ_iff.1 k.2)).ne'

/-- Over a field of characteristic zero the matrix in the basis of monomials is conjugate to the
matrix of the representation. -/
theorem eq_binomials_mul {n : ℕ} {A : sl (Fin 2) K} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hM : ∀ i k, M i k =
      if i = k then (n - 2 * k) * A.1 0 0
      else if (i : ℕ) + 1 = k then k * A.1 0 1
      else if (k : ℕ) + 1 = i then (n - k) * A.1 1 0
      else 0) :
    M = binomials K n * irreducible n A * (binomials K n)⁻¹ := by
  rw [binomials_mul_irreducible hM,
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_det_binomials K n)]

end Published2.SlTwo
