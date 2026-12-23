import Canon.Lemmas.FurtherNotions.SpinReduction.EquivariantDeformation
import Canon.Topology.ClassifyingReduction
import Canon.Topology.RotationGroup

/-!
# Families of vectors that are positive for a classifying pair

A linearly independent family of vectors is the image of an orthonormal one under the positive
square root of its Gram matrix, and this decomposition commutes with rotations. If the family comes
from a frame of a classifying pair of the rotation group by a matrix of positive determinant, the
orthonormal family is a frame of the pair.

## Main definitions

* `FurtherNotions.polarFamily a`: the orthonormal family next to `a`.
* `FurtherNotions.polarMatrix a`: the positive square root of the Gram matrix of `a`.
* `FurtherNotions.IsPositiveFamily φ a`: the family `a` is positive for the pair.

## Main results

* `FurtherNotions.sum_polarFamily`: the decomposition.
* `FurtherNotions.IsPositiveFamily.exists_eq_polarFamily`: the orthonormal family is a frame of the
  pair.
-/

open Module Matrix FurtherNotions.SpinReduction Bundle
open scoped MatrixOrder

noncomputable section

namespace FurtherNotions

variable {n : ℕ}

section Polar

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {a : Fin n → W}
  {R : Matrix (Fin n) (Fin n) ℝ}

/-- The Gram matrix of linear combinations. -/
theorem gram_sum_smul (R : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → W) :
    gram ℝ (fun j => ∑ i, R j i • a i) = R * gram ℝ a * Rᵀ := by
  ext i j
  simp only [gram_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The orthonormal family next to a linearly independent one: the inverse of the positive square
root of the Gram matrix is applied to the vectors. -/
def polarFamily (a : Fin n → W) : Fin n → W :=
  fun j => ∑ i, invSqrt (gram ℝ a) j i • a i

/-- The positive square root of the Gram matrix of a linearly independent family. -/
def polarMatrix (a : Fin n → W) : Matrix (Fin n) (Fin n) ℝ :=
  gram ℝ a * invSqrt (gram ℝ a)

/-- The positive square root of the Gram matrix is inverse to the matrix that makes the family
orthonormal. -/
theorem invSqrt_mul_polarMatrix (ha : LinearIndependent ℝ a) :
    invSqrt (gram ℝ a) * polarMatrix a = 1 := by
  rw [polarMatrix, ← Matrix.mul_assoc]
  exact invSqrt_mul_mul (posDef_gram_of_linearIndependent ha)

/-- The positive square root of the Gram matrix is positive definite. -/
theorem posDef_polarMatrix (ha : LinearIndependent ℝ a) : (polarMatrix a).PosDef :=
  inv_eq_right_inv (invSqrt_mul_polarMatrix ha) ▸
    (posDef_invSqrt (posDef_gram_of_linearIndependent ha)).inv

/-- A linearly independent family is the image of the orthonormal one next to it under the positive
square root of its Gram matrix. -/
theorem sum_polarFamily (ha : LinearIndependent ℝ a) (i : Fin n) :
    ∑ j, polarMatrix a i j • polarFamily a j = a i := by
  simp only [polarFamily, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply,
    mul_eq_one_comm.1 (invSqrt_mul_polarMatrix ha), Matrix.one_apply]
  simp

/-- The inverse of the positive square root of the Gram matrix of a rotated family. -/
theorem invSqrt_gram_rotate (ha : LinearIndependent ℝ a) (hR : R ∈ orthogonalGroup (Fin n) ℝ) :
    invSqrt (gram ℝ fun j => ∑ i, R j i • a i) = R * invSqrt (gram ℝ a) * Rᵀ := by
  have h := invSqrt_conj (A := Rᵀ) (posDef_gram_of_linearIndependent ha)
    ((mem_orthogonalGroup_iff _ ℝ).2 (by
      rw [transpose_transpose]
      exact (mem_orthogonalGroup_iff' _ ℝ).1 hR))
  rwa [transpose_transpose, ← gram_sum_smul] at h

/-- The orthonormal family next to a rotated family is rotated. -/
theorem polarFamily_rotate (ha : LinearIndependent ℝ a) (hR : R ∈ orthogonalGroup (Fin n) ℝ)
    (j : Fin n) : polarFamily (fun j => ∑ i, R j i • a i) j = ∑ i, R j i • polarFamily a i := by
  have h : R * invSqrt (gram ℝ a) * Rᵀ * R = R * invSqrt (gram ℝ a) := by
    rw [Matrix.mul_assoc, show Rᵀ * R = 1 from (mem_orthogonalGroup_iff' _ ℝ).1 hR, mul_one]
  simp only [polarFamily, invSqrt_gram_rotate ha hR, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => (R j i * invSqrt (gram ℝ a) i k) • a k)]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h]

/-- The positive square root of the Gram matrix of a rotated family. -/
theorem polarMatrix_rotate (ha : LinearIndependent ℝ a) (hR : R ∈ orthogonalGroup (Fin n) ℝ) :
    polarMatrix (fun j => ∑ i, R j i • a i) = R * polarMatrix a * Rᵀ := by
  rw [polarMatrix, invSqrt_gram_rotate ha hR, gram_sum_smul, polarMatrix]
  calc R * gram ℝ a * Rᵀ * (R * invSqrt (gram ℝ a) * Rᵀ)
      = R * gram ℝ a * (Rᵀ * R) * invSqrt (gram ℝ a) * Rᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show Rᵀ * R = 1 from (mem_orthogonalGroup_iff' _ ℝ).1 hR, mul_one, Matrix.mul_assoc R]

end Polar

/-- A matrix in rotated coordinates, applied to the rotated vectors. -/
theorem sum_conj_smul {W : Type*} [AddCommGroup W] [Module ℝ W] {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) (N : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → W) (j : Fin n) :
    ∑ i, (R * N * Rᵀ) i j • ∑ k, R i k • w k = ∑ i, R j i • ∑ k, N k i • w k := by
  have h : Rᵀ * (R * N * Rᵀ) = N * Rᵀ := by
    rw [Matrix.mul_assoc R, ← Matrix.mul_assoc, hR, one_mul]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => (R j i * N k i) • w k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  have h1 := congrFun (congrFun h k) j
  simp only [Matrix.mul_apply (M := Rᵀ), Matrix.mul_apply (M := N), transpose_apply] at h1
  simp only [mul_comm (R j _), ← h1, mul_comm (R _ k)]

variable {X Q : Type*} [TopologicalSpace X] {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {φ : Q → (orthonormalFrameBundle n E).TotalSpace} {y : X} {a : Fin n → E y}

/-- A family of vectors of a fibre is positive for the map `φ` to the frames if it is the image of a
frame in the range of `φ` under a matrix of positive determinant. -/
def IsPositiveFamily (φ : Q → (orthonormalFrameBundle n E).TotalSpace) {y : X} (a : Fin n → E y) :
    Prop :=
  ∃ (q : Q) (b : OrthonormalBasis (Fin n) ℝ (E y)) (h : Matrix (Fin n) (Fin n) ℝ),
    φ q = OrthonormalFrameB.mk y b ∧ 0 < h.det ∧ ∀ i, a i = ∑ k, h i k • b k

namespace IsPositiveFamily

/-- A positive family is linearly independent. -/
theorem linearIndependent (ha : IsPositiveFamily φ a) : LinearIndependent ℝ a := by
  obtain ⟨q, b, h, -, hd, hab⟩ := ha
  have hdet : b.toBasis.det a = h.det := by
    rw [Basis.det_apply, ← det_transpose]
    congr 1
    ext j i
    simp [Basis.toMatrix_apply, hab]
  exact (b.toBasis.is_basis_iff_det.2 (hdet ▸ hd.ne'.isUnit)).1

/-- A matrix of positive determinant carries a positive family to a positive one. -/
theorem sum_smul (ha : IsPositiveFamily φ a) {R : Matrix (Fin n) (Fin n) ℝ} (hR : 0 < R.det) :
    IsPositiveFamily φ fun j => ∑ i, R j i • a i := by
  obtain ⟨q, b, h, hq, hd, hab⟩ := ha
  refine ⟨q, b, R * h, hq, (det_mul R h).symm ▸ mul_pos hR hd, fun j => ?_⟩
  simp only [hab, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

end IsPositiveFamily

variable [TopologicalSpace Q] [MulAction (rotationGroup n) Q] {pr : Q → X}
  (hφ : IsClassifyingReduction (rotationGroup.inclusion n :
    rotationGroup n →* orthogonalGroup (Fin n) ℝ) pr φ)

include hφ

/-- The orthonormal family next to a positive one is a frame of the pair. -/
theorem IsPositiveFamily.exists_eq_polarFamily (ha : IsPositiveFamily φ a) :
    ∃ (q : Q) (b : OrthonormalBasis (Fin n) ℝ (E y)), φ q = OrthonormalFrameB.mk y b ∧
      ∀ j, b j = polarFamily a j := by
  have hG := posDef_gram_of_linearIndependent ha.linearIndependent
  obtain ⟨q, b, h, hq, hd, hab⟩ := ha
  obtain rfl : a = fun i => ∑ k, h i k • b k := funext hab
  let R := invSqrt (gram ℝ fun i => ∑ k, h i k • b k) * h
  have hR : R * Rᵀ = 1 := by
    have h1 := invSqrt_mul_mul hG
    nth_rw 2 [gram_sum_smul] at h1
    rw [(gram_eq_one_iff_orthonormal (𝕜 := ℝ)).2 b.orthonormal, mul_one] at h1
    rw [transpose_mul, show (invSqrt _)ᵀ = _ from (posDef_invSqrt hG).isHermitian.eq, ← h1]
    simp only [R, Matrix.mul_assoc]
  have hRd : R.det = 1 := by
    have h1 := congrArg det hR
    rw [det_mul, det_transpose, det_one] at h1
    have h2 : 0 < R.det := (det_mul _ h).symm ▸ mul_pos (posDef_invSqrt hG).det_pos hd
    nlinarith
  let g : rotationGroup n :=
    ⟨⟨R, (mem_orthogonalGroup_iff (Fin n) ℝ).2 hR⟩, MonoidHom.mem_ker.2 hRd⟩
  refine ⟨g • q, rotateBasis g.1 b, ?_, fun j => ?_⟩
  · rw [hφ.2.2.2.2, hq]
    rfl
  · rw [rotateBasis_apply]
    simp only [polarFamily, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply]
    rfl

/-- Two points of a classifying pair with one frame are equal. -/
theorem injective_of_isClassifyingReduction : Function.Injective φ := by
  intro q q' h
  obtain ⟨g, rfl⟩ := hφ.1.exists_smul_eq
    ((hφ.2.2.2.1 q).symm.trans ((congrArg _ h).trans (hφ.2.2.2.1 q')))
  rw [hφ.2.2.2.2] at h
  obtain rfl : g = 1 := Subtype.ext
    (OrthonormalFrameB.smul_left_injective (φ q) ((one_smul _ _).trans h)).symm
  exact (one_smul _ q).symm

end FurtherNotions
