/-
Matrices that preserve the standard symplectic form with consecutive pairs.
-/
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Symplectic matrices for consecutive pairs

The standard symplectic form on `R²ᵐ`, for a commutative ring `R`, can be written with the two
members of each pair of a symplectic basis in consecutive places: its matrix has the entry `1` at
`(2 k, 2 k + 1)`, the entry `-1` at `(2 k + 1, 2 k)` and `0` elsewhere.  Mathlib's `Matrix.J`
lists the first members of all pairs before the second members, with the opposite sign.  This
file compares the two and transports to the first form the fact that a matrix preserving the
form has determinant `1`.

## Main results

* `Matrix.pairs_submatrix_eq_neg_J`: the matrix of consecutive pairs, with the even places
  before the odd places, is `-Matrix.J`.
* `Matrix.det_eq_one_of_transpose_mul_pairs_mul`: a matrix `S` with `Sᵀ P S = P`, for the matrix
  `P` of consecutive pairs, has determinant `1`.
-/

open Matrix

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The map from `Fin m ⊕ Fin m` to `Fin (2 m)` that sends the left terms to the even numbers
and the right terms to the odd numbers is bijective. -/
theorem bijective_sumElim_even_odd (m : ℕ) :
    Function.Bijective (Sum.elim (fun i : Fin m => (⟨2 * i, by omega⟩ : Fin (2 * m)))
      (fun i : Fin m => (⟨2 * i + 1, by omega⟩ : Fin (2 * m)))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [two_mul]⟩
  rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
  · congr 1
    exact Fin.ext (by omega)
  · omega
  · omega
  · congr 1
    exact Fin.ext (by omega)

/-- The matrix of consecutive pairs, with the entry `1` at `(2 k, 2 k + 1)`, the entry `-1` at
`(2 k + 1, 2 k)` and `0` elsewhere, becomes `-Matrix.J` when the even places are listed before
the odd places. -/
theorem pairs_submatrix_eq_neg_J (m : ℕ) :
    (Matrix.of fun i j : Fin (2 * m) =>
        if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then (1 : R)
        else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0).submatrix
      (Equiv.ofBijective _ (bijective_sumElim_even_odd m))
      (Equiv.ofBijective _ (bijective_sumElim_even_odd m)) = -Matrix.J (Fin m) R := by
  ext (i | i) (j | j)
  · show (if (2 * (i : ℕ)) % 2 = 0 ∧ 2 * (j : ℕ) = 2 * i + 1 then (1 : R)
      else if (2 * (j : ℕ)) % 2 = 0 ∧ 2 * (i : ℕ) = 2 * j + 1 then -1 else 0) = _
    rw [if_neg (by omega), if_neg (by omega)]
    simp [Matrix.J]
  · show (if (2 * (i : ℕ)) % 2 = 0 ∧ 2 * (j : ℕ) + 1 = 2 * i + 1 then (1 : R)
      else if (2 * (j : ℕ) + 1) % 2 = 0 ∧ 2 * (i : ℕ) = 2 * j + 1 + 1 then -1 else 0) = _
    by_cases hij : i = j
    · rw [if_pos (by subst hij; omega)]
      simp [Matrix.J, hij]
    · rw [if_neg (by rw [Fin.ext_iff] at hij; omega), if_neg (by omega)]
      simp [Matrix.J, hij]
  · show (if (2 * (i : ℕ) + 1) % 2 = 0 ∧ 2 * (j : ℕ) = 2 * i + 1 + 1 then (1 : R)
      else if (2 * (j : ℕ)) % 2 = 0 ∧ 2 * (i : ℕ) + 1 = 2 * j + 1 then -1 else 0) = _
    by_cases hij : i = j
    · rw [if_neg (by omega), if_pos (by subst hij; omega)]
      simp [Matrix.J, hij]
    · rw [if_neg (by omega), if_neg (by rw [Fin.ext_iff] at hij; omega)]
      simp [Matrix.J, hij]
  · show (if (2 * (i : ℕ) + 1) % 2 = 0 ∧ 2 * (j : ℕ) + 1 = 2 * i + 1 + 1 then (1 : R)
      else if (2 * (j : ℕ) + 1) % 2 = 0 ∧ 2 * (i : ℕ) + 1 = 2 * j + 1 + 1 then -1 else 0) = _
    rw [if_neg (by omega), if_neg (by omega)]
    simp [Matrix.J]

/-- A matrix `S` of size `2 m` that preserves the symplectic form with consecutive pairs,
`Sᵀ P S = P` where `P` has the entry `1` at `(2 k, 2 k + 1)`, the entry `-1` at `(2 k + 1, 2 k)`
and `0` elsewhere, has determinant `1`. -/
theorem det_eq_one_of_transpose_mul_pairs_mul {m : ℕ}
    (S : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (h : Sᵀ * (Matrix.of fun i j : Fin (2 * m) =>
        if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then (1 : R)
        else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0) * S =
      Matrix.of fun i j : Fin (2 * m) =>
        if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then (1 : R)
        else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0) :
    S.det = 1 := by
  set P : Matrix (Fin (2 * m)) (Fin (2 * m)) R := Matrix.of fun i j : Fin (2 * m) =>
    if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then (1 : R)
    else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0 with hP
  set e : Fin m ⊕ Fin m ≃ Fin (2 * m) := Equiv.ofBijective _ (bijective_sumElim_even_odd m)
    with he
  have hJ : P.submatrix e e = -Matrix.J (Fin m) R := pairs_submatrix_eq_neg_J m
  have hA : (Sᵀ.submatrix e e) ∈ Matrix.symplecticGroup (Fin m) R := by
    rw [SymplecticGroup.mem_iff]
    have h3 : (Sᵀ * P * S).submatrix e e = P.submatrix e e := by rw [h]
    rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e, hJ] at h3
    have h4 : (Sᵀ.submatrix e e)ᵀ = S.submatrix e e := by
      rw [Matrix.transpose_submatrix, Matrix.transpose_transpose]
    rw [h4]
    have h5 := congrArg (fun M => -M) h3
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg] at h5
    exact h5
  have hdet := SymplecticGroup.det_eq_one hA
  rwa [Matrix.det_submatrix_equiv_self, Matrix.det_transpose] at hdet

end Matrix
