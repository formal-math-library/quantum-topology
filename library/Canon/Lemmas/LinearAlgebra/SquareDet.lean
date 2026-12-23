/-
The square of the determinant of a square matrix with differently indexed rows and columns.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.EquivFin

/-!
# Squared determinants without orders

A matrix with as many rows as columns, indexed by different types, has a determinant up to sign.
Its square is the determinant of the transpose times the matrix, which needs no orders.

## Main results

* `Matrix.sqDet_mul`: it is multiplicative.
* `Matrix.sqDet_fromBlocks_zero₂₁`: it is multiplicative on triangular blocks.
-/

namespace Matrix

variable {R : Type*} [CommRing R] {l m n o : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype o]
  [DecidableEq n]

/-- The square of the determinant of a matrix with as many rows as columns. -/
def sqDet (A : Matrix m n R) : R :=
  (Aᵀ * A).det

/-- The squared determinant does not depend on the orders of rows and columns. -/
theorem sqDet_submatrix [DecidableEq o] (A : Matrix m n R) (e : l ≃ m) (f : o ≃ n) :
    sqDet (A.submatrix e f) = sqDet A := by
  rw [sqDet, sqDet, transpose_submatrix, submatrix_mul_equiv, det_submatrix_equiv_self]

/-- For a square matrix it is the square of the determinant. -/
theorem sqDet_eq_sq [DecidableEq m] (A : Matrix m m R) : sqDet A = A.det ^ 2 := by
  rw [sqDet, det_mul, det_transpose, sq]

/-- It is the square of the determinant in any order of the rows. -/
theorem sqDet_eq_sq_submatrix (A : Matrix m n R) (e : n ≃ m) :
    sqDet A = (A.submatrix e id).det ^ 2 := by
  rw [← sqDet_eq_sq, ← sqDet_submatrix A e (Equiv.refl n)]
  rfl

/-- **The squared determinant is multiplicative.** -/
theorem sqDet_mul [DecidableEq m] (A : Matrix l m R) (B : Matrix m n R) (h : Fintype.card l =
    Fintype.card m)
    (h' : Fintype.card m = Fintype.card n) : sqDet (A * B) = sqDet A * sqDet B := by
  classical
  obtain ⟨e⟩ := Fintype.card_eq.1 h.symm
  obtain ⟨f⟩ := Fintype.card_eq.1 h'
  rw [← sqDet_submatrix (A * B) e f, submatrix_mul A B e id f Function.bijective_id,
    sqDet_eq_sq, det_mul, mul_pow, ← sqDet_eq_sq, ← sqDet_eq_sq]
  exact congrArg₂ (· * ·) (sqDet_submatrix A e (Equiv.refl m)) (sqDet_submatrix B (Equiv.refl m) f)

/-- The squared determinant of triangular blocks. -/
theorem sqDet_fromBlocks_zero₂₁ [DecidableEq m] (A : Matrix l m R) (B : Matrix l n R) (D : Matrix o
    n R)
    (h : Fintype.card l = Fintype.card m) (h' : Fintype.card o = Fintype.card n) :
    sqDet (fromBlocks A B 0 D) = sqDet A * sqDet D := by
  classical
  obtain ⟨e⟩ := Fintype.card_eq.1 h.symm
  obtain ⟨f⟩ := Fintype.card_eq.1 h'.symm
  rw [sqDet_eq_sq_submatrix A e, sqDet_eq_sq_submatrix D f, ← mul_pow,
    sqDet_eq_sq_submatrix _ (e.sumCongr f)]
  congr 1
  rw [← det_fromBlocks_zero₂₁ (A.submatrix e id) (B.submatrix e id) (D.submatrix f id)]
  congr 1
  ext (i | i) (j | j) <;> rfl

/-- An integral matrix with an integral right inverse has squared determinant one. -/
theorem sqDet_eq_one_of_mul_eq_one [DecidableEq m] (A : Matrix m n ℤ) (B : Matrix n m ℤ)
    (h : Fintype.card m = Fintype.card n) (hAB : A * B = 1) :
    sqDet A = 1 := by
  obtain ⟨e⟩ := Fintype.card_eq.1 h.symm
  have hu : IsUnit (A.submatrix e id).det := by
    refine IsUnit.of_mul_eq_one (B.submatrix id e).det ?_
    rw [← det_mul, ← submatrix_mul A B e id e Function.bijective_id, det_submatrix_equiv_self,
      hAB, det_one]
  rw [sqDet_eq_sq_submatrix A e]
  rcases Int.isUnit_iff.1 hu with h | h <;> simp [h]

/-- The squared determinant commutes with ring homomorphisms. -/
theorem sqDet_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix m n R) :
    sqDet (A.map f) = f (sqDet A) := by
  rw [sqDet, sqDet, f.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map]

end Matrix
