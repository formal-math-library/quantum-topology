/-
Inertia of the Gram matrices of an integral symmetric bilinear form.
-/
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Reindex
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Inertia of Gram matrices

The Gram matrices of a symmetric bilinear form `V × V → ℤ` in two bases of `V` are congruent by an
integer matrix of determinant `±1`.  By Sylvester's law of inertia they have, as real matrices,
the same numbers of positive and of negative eigenvalues and the same signature.

* `Matrix.signature_submatrix_equiv`: the signature under a renaming of rows and columns.
* `Matrix.isSymm_toBilin'`: the form of a symmetric integer matrix is symmetric.
* `LinearMap.BilinForm.isHermitian_map_toMatrix`: the Gram matrix of a symmetric form, read as a
  real matrix, is symmetric.
* `LinearMap.BilinForm.posInertia_map_toMatrix_eq`, `negInertia_map_toMatrix_eq`,
  `signature_map_toMatrix_eq`: independence of the basis.
* `Matrix.posInertia_map_toMatrix_toBilin'`, `negInertia_map_toMatrix_toBilin'`,
  `signature_map_toMatrix_toBilin'`: the form of a symmetric integer matrix `M` on `ι → ℤ` has,
  in every basis, a Gram matrix with the inertia of `M`.
* `Matrix.posInertia_fromBlocks_zero`, `negInertia_fromBlocks_zero`: the inertia of a block
  diagonal matrix.
-/

open Module

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Renaming the rows and columns of a real square matrix by a bijection does not change its
signature. -/
theorem signature_submatrix_equiv (e : m ≃ n) (B : Matrix n n ℝ) :
    (B.submatrix e e).signature = B.signature := by
  unfold Matrix.signature
  rw [posInertia_submatrix_equiv, negInertia_submatrix_equiv]

/-- The bilinear form on `n → ℤ` of a symmetric integer matrix is symmetric. -/
theorem isSymm_toBilin' {M : Matrix n n ℤ} (hM : M.IsSymm) : (Matrix.toBilin' M).IsSymm := by
  refine ⟨fun x y => ?_⟩
  simp only [Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hM.apply i j]
  ring

/-- The characteristic polynomial of a real block diagonal matrix has the roots of those of the
two blocks. -/
theorem roots_charpoly_fromBlocks_zero (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 0 D).charpoly.roots = A.charpoly.roots + D.charpoly.roots := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂]
  exact Polynomial.roots_mul
    (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)

/-- The number of positive eigenvalues of a real block diagonal matrix is the sum of those of its
blocks. -/
theorem posInertia_fromBlocks_zero (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 0 D).posInertia = A.posInertia + D.posInertia := by
  unfold Matrix.posInertia
  rw [roots_charpoly_fromBlocks_zero, Multiset.filter_add, Multiset.card_add]

/-- The number of negative eigenvalues of a real block diagonal matrix is the sum of those of its
blocks. -/
theorem negInertia_fromBlocks_zero (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 0 D).negInertia = A.negInertia + D.negInertia := by
  unfold Matrix.negInertia
  rw [roots_charpoly_fromBlocks_zero, Multiset.filter_add, Multiset.card_add]

end Matrix

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The Gram matrix of a symmetric integral form, read as a real matrix, is symmetric. -/
theorem isHermitian_map_toMatrix (b : Basis ι ℤ V) {B : LinearMap.BilinForm ℤ V}
    (hB : B.IsSymm) :
    ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).IsHermitian := by
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply, hB.eq (b i) (b j)]

/-- The Gram matrices of a symmetric integral form in two bases are congruent, after a renaming
of the rows and columns, by a real matrix with invertible determinant. -/
theorem exists_map_toMatrix_submatrix_eq (b : Basis ι ℤ V) (c : Basis κ ℤ V)
    (B : LinearMap.BilinForm ℤ V) :
    ∃ (e : κ ≃ ι) (P : Matrix κ κ ℝ), IsUnit P.det ∧
      ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).submatrix e e =
        P.transpose * (LinearMap.BilinForm.toMatrix c B).map (Int.cast : ℤ → ℝ) * P := by
  let e : ι ≃ κ := b.indexEquiv c
  -- the change of basis matrix and its inverse, with columns and rows renamed
  let P : Matrix κ κ ℤ := (c.toMatrix b).submatrix _root_.id e.symm
  let P' : Matrix κ κ ℤ := (b.toMatrix c).submatrix e.symm _root_.id
  have hPP' : P * P' = 1 := by
    rw [← c.toMatrix_mul_toMatrix_flip b]
    ext i k
    simp only [P, P', Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e.symm fun j => c.toMatrix b i j * b.toMatrix c j k
  have hdetP : IsUnit P.det := Matrix.isUnit_det_of_right_inverse hPP'
  have hP : (LinearMap.BilinForm.toMatrix b B).submatrix e.symm e.symm =
      P.transpose * LinearMap.BilinForm.toMatrix c B * P := by
    ext i j
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix c b B]
    simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
  refine ⟨e.symm, P.map (Int.cast : ℤ → ℝ), ?_, ?_⟩
  · rw [← Int.cast_det]
    exact (Int.castRingHom ℝ).isUnit_map hdetP
  · rw [Matrix.submatrix_map, hP]
    ext i j
    simp [Matrix.mul_apply]

/-- Sylvester's law of inertia for Gram matrices: the Gram matrices of a symmetric integral form
in two bases have the same number of positive eigenvalues. -/
theorem posInertia_map_toMatrix_eq (b : Basis ι ℤ V) (c : Basis κ ℤ V)
    {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm) :
    ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).posInertia =
      ((LinearMap.BilinForm.toMatrix c B).map (Int.cast : ℤ → ℝ)).posInertia := by
  obtain ⟨e, P, hdet, h⟩ := exists_map_toMatrix_submatrix_eq b c B
  rw [← Matrix.posInertia_submatrix_equiv e, h,
    (isHermitian_map_toMatrix c hB).posInertia_congr _ hdet]

/-- Sylvester's law of inertia for Gram matrices: the Gram matrices of a symmetric integral form
in two bases have the same number of negative eigenvalues. -/
theorem negInertia_map_toMatrix_eq (b : Basis ι ℤ V) (c : Basis κ ℤ V)
    {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm) :
    ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).negInertia =
      ((LinearMap.BilinForm.toMatrix c B).map (Int.cast : ℤ → ℝ)).negInertia := by
  obtain ⟨e, P, hdet, h⟩ := exists_map_toMatrix_submatrix_eq b c B
  rw [← Matrix.negInertia_submatrix_equiv e, h,
    (isHermitian_map_toMatrix c hB).negInertia_congr _ hdet]

/-- Sylvester's law of inertia for Gram matrices: the Gram matrices of a symmetric integral form
in two bases have the same signature. -/
theorem signature_map_toMatrix_eq (b : Basis ι ℤ V) (c : Basis κ ℤ V)
    {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm) :
    ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).signature =
      ((LinearMap.BilinForm.toMatrix c B).map (Int.cast : ℤ → ℝ)).signature := by
  unfold Matrix.signature
  rw [posInertia_map_toMatrix_eq b c hB, negInertia_map_toMatrix_eq b c hB]

end LinearMap.BilinForm

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- In every basis of `ι → ℤ`, the Gram matrix of the form of a symmetric integer matrix `M` has
as many positive eigenvalues as `M`. -/
theorem posInertia_map_toMatrix_toBilin' (c : Basis κ ℤ (ι → ℤ)) {M : Matrix ι ι ℤ}
    (hM : M.IsSymm) :
    ((LinearMap.BilinForm.toMatrix c (Matrix.toBilin' M)).map (Int.cast : ℤ → ℝ)).posInertia =
      (M.map (Int.cast : ℤ → ℝ)).posInertia := by
  rw [LinearMap.BilinForm.posInertia_map_toMatrix_eq c (Pi.basisFun ℤ ι) (isSymm_toBilin' hM),
    LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']

/-- In every basis of `ι → ℤ`, the Gram matrix of the form of a symmetric integer matrix `M` has
as many negative eigenvalues as `M`. -/
theorem negInertia_map_toMatrix_toBilin' (c : Basis κ ℤ (ι → ℤ)) {M : Matrix ι ι ℤ}
    (hM : M.IsSymm) :
    ((LinearMap.BilinForm.toMatrix c (Matrix.toBilin' M)).map (Int.cast : ℤ → ℝ)).negInertia =
      (M.map (Int.cast : ℤ → ℝ)).negInertia := by
  rw [LinearMap.BilinForm.negInertia_map_toMatrix_eq c (Pi.basisFun ℤ ι) (isSymm_toBilin' hM),
    LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']

/-- In every basis of `ι → ℤ`, the Gram matrix of the form of a symmetric integer matrix `M` has
the signature of `M`. -/
theorem signature_map_toMatrix_toBilin' (c : Basis κ ℤ (ι → ℤ)) {M : Matrix ι ι ℤ}
    (hM : M.IsSymm) :
    ((LinearMap.BilinForm.toMatrix c (Matrix.toBilin' M)).map (Int.cast : ℤ → ℝ)).signature =
      (M.map (Int.cast : ℤ → ℝ)).signature := by
  unfold Matrix.signature
  rw [posInertia_map_toMatrix_toBilin' c hM, negInertia_map_toMatrix_toBilin' c hM]

end Matrix
