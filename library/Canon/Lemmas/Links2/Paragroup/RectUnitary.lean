import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Unitary matrices between two index types

A matrix with complex entries whose rows and columns may be indexed differently is unitary when it
times its adjoint is one on both sides.  Such matrices can be relabelled, multiplied and put on a
diagonal.

## Main results

* `Published2.Paragroup.IsRectUnitary`
* `Published2.Paragroup.IsRectUnitary.mul`, `submatrix`, `blockDiagonal'`.
* `Published2.Paragroup.IsRectUnitary.conj`: conjugation by a unitary matrix.
-/

open Matrix

namespace Published2.Paragroup

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m]
  [DecidableEq n]

/-- A unitary matrix whose rows and columns may be indexed by different types. -/
structure IsRectUnitary (M : Matrix m n ℂ) : Prop where
  /-- The rows are orthonormal. -/
  mul_conjTranspose : M * Mᴴ = 1
  /-- The columns are orthonormal. -/
  conjTranspose_mul : Mᴴ * M = 1

namespace IsRectUnitary

theorem mul {M : Matrix l m ℂ} {N : Matrix m n ℂ} (hM : IsRectUnitary M) (hN : IsRectUnitary N) :
    IsRectUnitary (M * N) where
  mul_conjTranspose := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N, hN.mul_conjTranspose,
      Matrix.one_mul, hM.mul_conjTranspose]
  conjTranspose_mul := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM.conjTranspose_mul,
      Matrix.one_mul, hN.conjTranspose_mul]

omit [Fintype l] [DecidableEq l] in
theorem submatrix {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
    {M : Matrix m n ℂ} (hM : IsRectUnitary M) (e : m' ≃ m) (f : n' ≃ n) :
    IsRectUnitary (M.submatrix e f) where
  mul_conjTranspose := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hM.mul_conjTranspose, submatrix_one_equiv]
  conjTranspose_mul := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hM.conjTranspose_mul, submatrix_one_equiv]

theorem one : IsRectUnitary (1 : Matrix m m ℂ) where
  mul_conjTranspose := by rw [conjTranspose_one, Matrix.one_mul]
  conjTranspose_mul := by rw [conjTranspose_one, Matrix.one_mul]

theorem blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {m n : o → Type*}
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)]
    {M : ∀ i, Matrix (m i) (n i) ℂ} (hM : ∀ i, IsRectUnitary (M i)) :
    IsRectUnitary (Matrix.blockDiagonal' M) where
  mul_conjTranspose := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (hM i).mul_conjTranspose)
  conjTranspose_mul := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (hM i).conjTranspose_mul)

/-- Conjugation by a unitary matrix is a homomorphism of star algebras. -/
noncomputable def conj {M : Matrix m n ℂ} (hM : IsRectUnitary M) :
    Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ where
  toFun x := M * x * Mᴴ
  map_one' := by rw [Matrix.mul_one, hM.mul_conjTranspose]
  map_mul' x y := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM.conjTranspose_mul, Matrix.one_mul]
  map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hM.mul_conjTranspose]
  map_star' x := by
    simp only [star_eq_conjTranspose, Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]

end IsRectUnitary

end Published2.Paragroup
