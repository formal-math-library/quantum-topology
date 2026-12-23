/-
The numbers of positive and of negative eigenvalues under a renaming of rows and columns.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Inertia under a renaming of the rows and columns

Renaming the rows and columns of a real square matrix by a bijection does not change its
characteristic polynomial, hence neither the number of its positive eigenvalues nor the number of
its negative eigenvalues.

* `Matrix.posInertia_submatrix_equiv`, `Matrix.negInertia_submatrix_equiv`: the two numbers for
  `B.submatrix e e`, with `e` a bijection.
* `Matrix.posInertia_map_intCast_eq_of_equiv`, `Matrix.negInertia_map_intCast_eq_of_equiv`: two
  integer matrices that agree under a bijection of their index sets have the same numbers.
-/

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Renaming the rows and columns of a real square matrix by a bijection does not change the
number of its positive eigenvalues. -/
theorem posInertia_submatrix_equiv (e : m ≃ n) (B : Matrix n n ℝ) :
    (B.submatrix e e).posInertia = B.posInertia := by
  unfold posInertia
  rw [show B.submatrix e e = reindex e.symm e.symm B from rfl, charpoly_reindex]

/-- Renaming the rows and columns of a real square matrix by a bijection does not change the
number of its negative eigenvalues. -/
theorem negInertia_submatrix_equiv (e : m ≃ n) (B : Matrix n n ℝ) :
    (B.submatrix e e).negInertia = B.negInertia := by
  unfold negInertia
  rw [show B.submatrix e e = reindex e.symm e.symm B from rfl, charpoly_reindex]

/-- Two integer matrices that agree under a bijection of their index sets have the same number of
positive eigenvalues. -/
theorem posInertia_map_intCast_eq_of_equiv (e : m ≃ n) (B : Matrix m m ℤ) (C : Matrix n n ℤ)
    (h : ∀ a b, B a b = C (e a) (e b)) :
    (B.map (Int.cast : ℤ → ℝ)).posInertia = (C.map (Int.cast : ℤ → ℝ)).posInertia := by
  have hB : B.map (Int.cast : ℤ → ℝ) = (C.map (Int.cast : ℤ → ℝ)).submatrix e e := by
    ext a b
    simp [h a b]
  rw [hB, posInertia_submatrix_equiv]

/-- Two integer matrices that agree under a bijection of their index sets have the same number of
negative eigenvalues. -/
theorem negInertia_map_intCast_eq_of_equiv (e : m ≃ n) (B : Matrix m m ℤ) (C : Matrix n n ℤ)
    (h : ∀ a b, B a b = C (e a) (e b)) :
    (B.map (Int.cast : ℤ → ℝ)).negInertia = (C.map (Int.cast : ℤ → ℝ)).negInertia := by
  have hB : B.map (Int.cast : ℤ → ℝ) = (C.map (Int.cast : ℤ → ℝ)).submatrix e e := by
    ext a b
    simp [h a b]
  rw [hB, negInertia_submatrix_equiv]

end Matrix
