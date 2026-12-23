/-
The inertia of a hermitian matrix through its realification.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.Isotropic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Realification of complex matrices

A complex matrix `A = X + i Y` acts on real vectors of twice the size by the block matrix
`[[X, -Y], [Y, X]]`.  For a hermitian `A` this real matrix is symmetric and its inertia is twice
that of `A`, so the lemmas on the inertia of real symmetric matrices apply to hermitian forms.

## Main results

* `Matrix.posInertia_realification`, `Matrix.negInertia_realification`,
  `Matrix.signature_realification`: the inertia of the realification.
* `Matrix.signature_realification_congr`: invariance under congruence.
* `Matrix.signature_realification_fromBlocks_zero`: additivity on block diagonal matrices.
* `Matrix.signature_realification_fromBlocks_schur`: splitting off an invertible diagonal block.

This file contains lemmas and the auxiliary `Matrix.realification` only.
-/

open Complex ComplexConjugate

namespace Matrix

variable {m n k : Type*}

/-- The real block matrix `[[Re A, -Im A], [Im A, Re A]]` of a complex matrix `A`. -/
def realification (A : Matrix m n ℂ) : Matrix (m ⊕ m) (n ⊕ n) ℝ :=
  fromBlocks (A.map Complex.re) (-A.map Complex.im) (A.map Complex.im) (A.map Complex.re)

/-- The realification of the negative is the negative of the realification. -/
theorem realification_neg (A : Matrix m n ℂ) : (-A).realification = -A.realification := by
  ext (i | i) (j | j) <;> simp [realification]

/-- The realification is multiplicative. -/
theorem realification_mul [Fintype n] (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    (A * B).realification = A.realification * B.realification := by
  ext (i | i) (j | j) <;>
    simp [realification, mul_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← sub_eq_add_neg] <;> ring

/-- The realification of the identity is the identity. -/
theorem realification_one [DecidableEq n] : (1 : Matrix n n ℂ).realification = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [realification, one_apply, h]

/-- The realification of the conjugate transpose is the transpose of the realification. -/
theorem realification_conjTranspose (A : Matrix m n ℂ) :
    Aᴴ.realification = A.realificationᵀ := by
  ext (i | i) (j | j) <;> simp [realification]

/-- The realification of a hermitian matrix is symmetric. -/
theorem IsHermitian.realification {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.realification.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← realification_conjTranspose, hA.eq]

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The realification of an invertible matrix is invertible. -/
theorem isUnit_det_realification {A : Matrix n n ℂ} (hA : IsUnit A.det) :
    IsUnit A.realification.det := by
  refine isUnit_det_of_right_inverse (B := A⁻¹.realification) ?_
  rw [← realification_mul, mul_nonsing_inv _ hA, realification_one]

/-- The realification of a matrix with nonzero determinant has nonzero determinant. -/
theorem det_realification_ne_zero {A : Matrix n n ℂ} (hA : A.det ≠ 0) :
    A.realification.det ≠ 0 :=
  (isUnit_det_realification hA.isUnit).ne_zero

omit [Fintype n] in
/-- The realification of a real diagonal matrix is the doubled diagonal matrix. -/
theorem realification_diagonal (d : n → ℝ) :
    (diagonal fun i => (d i : ℂ)).realification = fromBlocks (diagonal d) 0 0 (diagonal d) := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [realification, diagonal, h]

/-- Congruence of hermitian matrices keeps the positive inertia of the realification. -/
theorem posInertia_realification_congr {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {P : Matrix n n ℂ} (hP : IsUnit P.det) :
    (Pᴴ * A * P).realification.posInertia = A.realification.posInertia := by
  rw [realification_mul, realification_mul, realification_conjTranspose,
    hA.realification.posInertia_congr _ (isUnit_det_realification hP)]

/-- Congruence of hermitian matrices keeps the negative inertia of the realification. -/
theorem negInertia_realification_congr {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {P : Matrix n n ℂ} (hP : IsUnit P.det) :
    (Pᴴ * A * P).realification.negInertia = A.realification.negInertia := by
  rw [realification_mul, realification_mul, realification_conjTranspose,
    hA.realification.negInertia_congr _ (isUnit_det_realification hP)]

/-- **Sylvester's law of inertia** for hermitian matrices, read on the realification. -/
theorem signature_realification_congr {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {P : Matrix n n ℂ} (hP : IsUnit P.det) :
    (Pᴴ * A * P).realification.signature = A.realification.signature := by
  unfold signature
  rw [posInertia_realification_congr hA hP, negInertia_realification_congr hA hP]

/-- The positive inertia of the realification is twice the number of positive eigenvalues. -/
theorem posInertia_realification {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.realification.posInertia = 2 * Fintype.card {i // 0 < hA.eigenvalues i} := by
  have hU : IsUnit (star (hA.eigenvectorUnitary : Matrix n n ℂ)).det := by
    refine isUnit_det_of_right_inverse (B := (hA.eigenvectorUnitary : Matrix n n ℂ)) ?_
    exact Unitary.coe_star_mul_self _
  set D : Matrix n n ℂ := diagonal fun i => (hA.eigenvalues i : ℂ) with hD
  have hDh : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ <| by
    funext i
    simp
  have hspec : A = (star (hA.eigenvectorUnitary : Matrix n n ℂ))ᴴ * D *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_conjTranspose]
    rfl
  conv_lhs => rw [hspec]
  rw [posInertia_realification_congr hDh hU, hD, realification_diagonal,
    posInertia_fromBlocks_zero, posInertia_diagonal, two_mul]

/-- The negative inertia of the realification is twice the number of negative eigenvalues. -/
theorem negInertia_realification {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.realification.negInertia = 2 * Fintype.card {i // hA.eigenvalues i < 0} := by
  have hU : IsUnit (star (hA.eigenvectorUnitary : Matrix n n ℂ)).det := by
    refine isUnit_det_of_right_inverse (B := (hA.eigenvectorUnitary : Matrix n n ℂ)) ?_
    exact Unitary.coe_star_mul_self _
  set D : Matrix n n ℂ := diagonal fun i => (hA.eigenvalues i : ℂ) with hD
  have hDh : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ <| by
    funext i
    simp
  have hspec : A = (star (hA.eigenvectorUnitary : Matrix n n ℂ))ᴴ * D *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_conjTranspose]
    rfl
  conv_lhs => rw [hspec]
  rw [negInertia_realification_congr hDh hU, hD, realification_diagonal,
    negInertia_fromBlocks_zero, negInertia_diagonal, two_mul]

/-- The signature of the realification is twice the number of positive eigenvalues minus the
number of negative ones. -/
theorem signature_realification {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.realification.signature = 2 * ((Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0}) := by
  unfold signature
  rw [posInertia_realification hA, negInertia_realification hA]
  push_cast
  ring

/-- The signature of the realification in terms of the roots of the complex characteristic
polynomial: twice the number with positive real part minus that with negative real part. -/
theorem signature_realification_eq_roots {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.realification.signature = 2 * (((A.charpoly.roots.filter fun x => 0 < x.re).card : ℤ) -
      (A.charpoly.roots.filter fun x => x.re < 0).card) := by
  rw [signature_realification hA, hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map,
    Multiset.filter_map, Multiset.card_map, Multiset.card_map, Fintype.card_subtype,
    Fintype.card_subtype]
  simp [Finset.card, Function.comp_def]

/-- Renaming rows and columns by a bijection keeps the signature of the realification. -/
theorem signature_realification_submatrix_equiv (e : m ≃ n) (A : Matrix n n ℂ) :
    (A.submatrix e e).realification.signature = A.realification.signature := by
  rw [← signature_submatrix_equiv (e.sumCongr e) A.realification]
  congr 1
  ext (i | i) (j | j) <;> simp [realification]

/-- The signature of the realification is additive on block diagonal matrices. -/
theorem signature_realification_fromBlocks_zero (A : Matrix m m ℂ) (D : Matrix n n ℂ) :
    (fromBlocks A 0 0 D).realification.signature =
      A.realification.signature + D.realification.signature := by
  have h : (fromBlocks A 0 0 D).realification =
      (fromBlocks A.realification 0 0 D.realification).submatrix (Equiv.sumSumSumComm m n m n)
        (Equiv.sumSumSumComm m n m n) := by
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [realification]
  rw [h, signature_submatrix_equiv]
  unfold signature
  rw [posInertia_fromBlocks_zero, negInertia_fromBlocks_zero]
  push_cast
  ring

/-- A hermitian block matrix with invertible lower diagonal block `D` has the signature of the
Schur complement of `D` plus that of `D`. -/
theorem signature_realification_fromBlocks_schur {A : Matrix m m ℂ} (B : Matrix m n ℂ)
    {D : Matrix n n ℂ} [Invertible D] (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (fromBlocks A B Bᴴ D).realification.signature =
      (A - B * ⅟D * Bᴴ).realification.signature + D.realification.signature := by
  have hinv : (⅟D).IsHermitian := by
    rw [invOf_eq_nonsing_inv]
    exact hD.inv
  have hS : (A - B * ⅟D * Bᴴ).IsHermitian := hA.sub (isHermitian_mul_mul_conjTranspose B hinv)
  have hM : (fromBlocks (A - B * ⅟D * Bᴴ) 0 0 D).IsHermitian :=
    hS.fromBlocks conjTranspose_zero hD
  have hl : (fromBlocks (1 : Matrix m m ℂ) (B * ⅟D) 0 (1 : Matrix n n ℂ)) =
      (fromBlocks (1 : Matrix m m ℂ) 0 (⅟D * Bᴴ) (1 : Matrix n n ℂ))ᴴ := by
    simp [fromBlocks_conjTranspose, hD.inv.eq]
  have hu : IsUnit (fromBlocks (1 : Matrix m m ℂ) 0 (⅟D * Bᴴ) (1 : Matrix n n ℂ)).det := by simp
  rw [fromBlocks_eq_of_invertible₂₂, hl, signature_realification_congr hM hu,
    signature_realification_fromBlocks_zero]

/-- A hermitian matrix with nonzero determinant whose realification vanishes on a subspace of
dimension `d` has signature at most `n - d` in absolute value. -/
theorem abs_signature_realification_le_of_isotropic {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hdet : A.det ≠ 0) (L : Submodule ℝ (n ⊕ n → ℝ))
    (hL : ∀ v ∈ L, v ⬝ᵥ A.realification *ᵥ v = 0) :
    |A.realification.signature| ≤ 2 * (Fintype.card n : ℤ) - 2 * Module.finrank ℝ L := by
  have hB := hA.realification
  have hp := hB.posInertia_add_finrank_le_of_isotropic L hL
  have hn := hB.neg.posInertia_add_finrank_le_of_isotropic L fun v hv => by
    rw [neg_mulVec, dotProduct_neg, hL v hv, neg_zero]
  rw [← negInertia_eq_posInertia_neg] at hn
  have hsum := posInertia_add_negInertia_eq_card_of_det_ne_zero hB
    (det_realification_ne_zero hdet)
  rw [Fintype.card_sum] at hp hn hsum
  unfold signature
  rw [abs_le]
  omega

end Matrix
