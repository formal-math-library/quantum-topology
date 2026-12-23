import Canon.Jacobi.ColouredOpenAlgebra
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The matrices of the two stages of gluing

For `p` variables the colours are doubled: the barred ones `Fin.castAdd p a`, at which legs are
differentiated, and the plain ones `Fin.natAdd p a`. The pairs made when the derivatives act
have the weights `-Q`, for `Q = [[-Λ, -1], [-1, 0]]`; a leg that is left gets a variable by the
rows of `U = [[Λ], [1]]`, so that the pairs made by the integral have the weights `-U Λ⁻¹ Uᵀ`.

## Main definitions and results

* `Jacobi.GaussianParts.firstMatrix Λ`: the matrix `Q`.
* `Jacobi.GaussianParts.substMatrix Λ`: the matrix `U`.
* `Jacobi.GaussianParts.firstMatrix_add_substMatrix_mul`: `Q + U Λ⁻¹ Uᵀ = [[0, 0], [0, Λ⁻¹]]`.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Matrix

variable {k : Type*} [CommRing k] {p : ℕ}

/-- The matrix `[[-Λ, -1], [-1, 0]]` on the barred and plain colours. -/
def firstMatrix (Λ : Matrix (Colour p) (Colour p) k) :
    Matrix (Colour (p + p)) (Colour (p + p)) k :=
  (fromBlocks (-Λ) (-1) (-1) 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The matrix `[[Λ], [1]]` from the barred and plain colours to the variables. -/
def substMatrix (Λ : Matrix (Colour p) (Colour p) k) : Matrix (Colour (p + p)) (Colour p) k :=
  (fromRows Λ 1).submatrix finSumFinEquiv.symm id

/-- The matrix of the first stage of a symmetric matrix is symmetric. -/
theorem isSymm_firstMatrix {Λ : Matrix (Colour p) (Colour p) k} (hΛ : Λ.IsSymm) :
    (firstMatrix Λ).IsSymm := by
  refine Matrix.IsSymm.submatrix ?_ _
  exact Matrix.IsSymm.fromBlocks hΛ.neg (by simp) (by simp [Matrix.IsSymm])

/-- The barred block of the first matrix is the negative of the given matrix. -/
theorem firstMatrix_castAdd_castAdd (Λ : Matrix (Colour p) (Colour p) k) (a b : Colour p) :
    firstMatrix Λ (Fin.castAdd p a) (Fin.castAdd p b) = -Λ a b := by
  simp [firstMatrix]

/-- The mixed block of the first matrix is minus the identity. -/
theorem firstMatrix_castAdd_natAdd (Λ : Matrix (Colour p) (Colour p) k) (a b : Colour p) :
    firstMatrix Λ (Fin.castAdd p a) (Fin.natAdd p b) =
      -(1 : Matrix (Colour p) (Colour p) k) a b := by
  rw [firstMatrix, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The plain block of the first matrix vanishes. -/
theorem firstMatrix_natAdd_natAdd (Λ : Matrix (Colour p) (Colour p) k) (a b : Colour p) :
    firstMatrix Λ (Fin.natAdd p a) (Fin.natAdd p b) = 0 := by
  rw [firstMatrix, submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The barred rows of the substitution matrix are those of the given matrix. -/
theorem substMatrix_castAdd (Λ : Matrix (Colour p) (Colour p) k) (a b : Colour p) :
    substMatrix Λ (Fin.castAdd p a) b = Λ a b := by
  simp [substMatrix]

/-- The plain rows of the substitution matrix are those of the identity. -/
theorem substMatrix_natAdd (Λ : Matrix (Colour p) (Colour p) k) (a b : Colour p) :
    substMatrix Λ (Fin.natAdd p a) b = (1 : Matrix (Colour p) (Colour p) k) a b := by
  rw [substMatrix, submatrix_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- **The weights of the two stages add up** to `[[0, 0], [0, Λ⁻¹]]`. -/
theorem firstMatrix_add_substMatrix_mul {Λ : Matrix (Colour p) (Colour p) k} (hΛ : Λ.IsSymm)
    (hu : IsUnit Λ.det) :
    firstMatrix Λ + substMatrix Λ * Λ⁻¹ * (substMatrix Λ)ᵀ =
      (fromBlocks 0 0 0 Λ⁻¹).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [substMatrix, transpose_submatrix, transpose_fromRows, hΛ.eq, transpose_one]
  have h : (fromRows Λ (1 : Matrix (Colour p) (Colour p) k)).submatrix finSumFinEquiv.symm id *
      Λ⁻¹ * (fromCols Λ (1 : Matrix (Colour p) (Colour p) k)).submatrix id finSumFinEquiv.symm =
        (fromRows Λ 1 * Λ⁻¹ * fromCols Λ 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
    rfl
  rw [h, fromRows_mul, Matrix.one_mul, fromRows_mul_fromCols, mul_nonsing_inv _ hu, Matrix.one_mul,
    Matrix.one_mul, nonsing_inv_mul _ hu, Matrix.mul_one, firstMatrix]
  ext i j
  rw [Matrix.add_apply, submatrix_apply, submatrix_apply, submatrix_apply, ← Matrix.add_apply,
    fromBlocks_add]
  simp

end GaussianParts

end Jacobi

end
