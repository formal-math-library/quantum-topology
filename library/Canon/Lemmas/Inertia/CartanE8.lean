/-
The Cartan matrix of type `E₈` is positive definite: its signature is `8`.
-/
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Diagonal
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The signature of the matrix `E₈`

Mathlib's Cartan matrix `CartanMatrix.E₈` is a symmetric integer matrix of determinant `1`.  It is
congruent, by an upper triangular integer matrix, to a diagonal matrix with positive entries, so
as a real matrix it has eight positive eigenvalues.

* `CartanMatrix.E₈Triangular`: the triangular matrix.
* `CartanMatrix.E₈Triangular_transpose_mul_E₈_mul`: the congruence.
* `CartanMatrix.signature_map_E₈`: the signature of `E₈` is `8`.
-/

namespace CartanMatrix

open Matrix

/-- An upper triangular integer matrix `P` with `Pᵀ E₈ P` diagonal. -/
def E₈Triangular : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 1, 2, 2, 2, 2, 2;
     0, 1, 0, 3, 3, 3, 3, 3;
     0, 0, 2, 4, 4, 4, 4, 4;
     0, 0, 0, 6, 6, 6, 6, 6;
     0, 0, 0, 0, 5, 5, 5, 5;
     0, 0, 0, 0, 0, 4, 4, 4;
     0, 0, 0, 0, 0, 0, 3, 3;
     0, 0, 0, 0, 0, 0, 0, 2]

set_option maxRecDepth 100000 in
/-- The matrix `E₈` is congruent to a diagonal matrix with positive entries:
`Pᵀ E₈ P = diag(2, 2, 6, 30, 20, 12, 6, 2)`. -/
theorem E₈Triangular_transpose_mul_E₈_mul :
    E₈Triangularᵀ * E₈ * E₈Triangular = Matrix.diagonal ![2, 2, 6, 30, 20, 12, 6, 2] := by
  decide

/-- The determinant of the triangular matrix `P` is `1440`. -/
theorem det_E₈Triangular : E₈Triangular.det = 1440 := by
  have h : E₈Triangular.BlockTriangular _root_.id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  rw [Matrix.det_of_isUpperTriangular h]
  decide

/-- The matrix `E₈`, regarded as a real matrix, has signature `8`: all its eigenvalues are
positive. -/
theorem signature_map_E₈ : (E₈.map (Int.cast : ℤ → ℝ)).signature = 8 := by
  have hH : (E₈.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    rw [E₈_isSymm.apply i j]
  have hdet : IsUnit (E₈Triangular.map (Int.cast : ℤ → ℝ)).det := by
    rw [← Int.cast_det, det_E₈Triangular]
    norm_num
  have hcongr : (E₈Triangular.map (Int.cast : ℤ → ℝ))ᵀ * E₈.map (Int.cast : ℤ → ℝ) *
      E₈Triangular.map (Int.cast : ℤ → ℝ) =
        Matrix.diagonal fun i => ((![2, 2, 6, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i : ℝ) := by
    have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M.map (Int.cast : ℤ → ℝ))
      E₈Triangular_transpose_mul_E₈_mul
    rw [← Matrix.diagonal_map (by simp : ((0 : ℤ) : ℝ) = 0), ← h]
    ext i j
    simp [Matrix.mul_apply]
  rw [← hH.signature_congr _ hdet, hcongr, signature_diagonal]
  have hs : ∀ i : Fin 8,
      (SignType.sign (((![2, 2, 6, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i : ℤ) : ℝ) : ℤ) = 1 := by
    intro i
    have hpos : (0 : ℤ) < (![2, 2, 6, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i := by
      revert i; decide
    have h' : (0 : ℝ) < (((![2, 2, 6, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i : ℤ) : ℝ) := by
      exact_mod_cast hpos
    rw [sign_pos h']; rfl
  simp only [hs]
  simp

end CartanMatrix
