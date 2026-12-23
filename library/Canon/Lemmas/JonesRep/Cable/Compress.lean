import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.BigOperators

/-!
# The matrix of an operator in an orthonormal family of real vectors

Let `e i`, for `i` in a finite type `ι`, be real vectors on a finite type `X` that are
orthonormal for the standard inner product. The compression `JonesRep.compress e M` of a complex
matrix `M` on `X` is the matrix with the entries `∑ x y, e i x * M x y * e j y`. When `M` maps the
span of the family into itself (`JonesRep.Preserves e M`, stated as `M * J = J * compress e M` for
the matrix `J` whose columns are the vectors), the compression is the matrix of the restriction
of `M` in the basis `e`; it is then multiplicative, and unitary when `M` is.

These are the tools that turn a unitary representation on the functions on `X` with an invariant
subspace spanned by an orthonormal family into a unitary matrix representation on `ι`.
-/

namespace JonesRep

open Matrix

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]

/-- The complex matrix whose columns are the real vectors `e i`. -/
def colMatrix (e : ι → X → ℝ) : Matrix X ι ℂ :=
  Matrix.of fun x i => (e i x : ℂ)

omit [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι] in
/-- The entry of `colMatrix e` in the row `x` and the column `i` is the coordinate `e i x`, as a
complex number. -/
@[simp]
theorem colMatrix_apply (e : ι → X → ℝ) (x : X) (i : ι) : colMatrix e x i = (e i x : ℂ) :=
  rfl

omit [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι] in
/-- The columns are real, so the conjugate transpose of the matrix is its transpose. -/
theorem conjTranspose_colMatrix (e : ι → X → ℝ) : (colMatrix e)ᴴ = (colMatrix e)ᵀ := by
  ext i x
  simp [Matrix.conjTranspose_apply]

/-- The vectors `e i` are orthonormal for the standard inner product. -/
def IsOrthonormalFamily (e : ι → X → ℝ) : Prop :=
  ∀ i j, ∑ x, e i x * e j x = if i = j then 1 else 0

omit [Fintype ι] [DecidableEq X] in
/-- Orthonormality says that the matrix of the columns is an isometry. -/
theorem IsOrthonormalFamily.transpose_mul_self {e : ι → X → ℝ} (he : IsOrthonormalFamily e) :
    (colMatrix e)ᵀ * colMatrix e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, colMatrix_apply]
  have h := he i j
  have h2 : ∑ x, ((e i x : ℂ)) * (e j x : ℂ) = ((∑ x, e i x * e j x : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [h2, h]
  split_ifs <;> simp

/-- The compression of a matrix on `X` to the family `e`: the entries are
`∑ x y, e i x * M x y * e j y`. -/
def compress (e : ι → X → ℝ) (M : Matrix X X ℂ) : Matrix ι ι ℂ :=
  (colMatrix e)ᵀ * M * colMatrix e

omit [Fintype ι] [DecidableEq X] [DecidableEq ι] in
/-- The entry of `compress e M` in the row `i` and the column `j` is the sum over all `x` and `y` of
the products `e i x * M x y * e j y`. -/
theorem compress_apply (e : ι → X → ℝ) (M : Matrix X X ℂ) (i j : ι) :
    compress e M i j = ∑ x, ∑ y, (e i x : ℂ) * M x y * (e j y : ℂ) := by
  unfold compress
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colMatrix_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The matrix `M` maps the span of the family `e` into itself, and `compress e M` is the matrix
of its restriction: `M (e j) = ∑ i, (compress e M) i j • e i` for all `j`. -/
def Preserves (e : ι → X → ℝ) (M : Matrix X X ℂ) : Prop :=
  M * colMatrix e = colMatrix e * compress e M

omit [DecidableEq X] [DecidableEq ι] in
/-- Compression is multiplicative when the second factor preserves the family. -/
theorem compress_mul {e : ι → X → ℝ} {M M' : Matrix X X ℂ} (h : Preserves e M') :
    compress e (M * M') = compress e M * compress e M' := by
  unfold Preserves at h
  calc compress e (M * M') = (colMatrix e)ᵀ * M * (M' * colMatrix e) := by
        unfold compress
        simp only [Matrix.mul_assoc]
    _ = (colMatrix e)ᵀ * M * (colMatrix e * compress e M') := by rw [h]
    _ = compress e M * compress e M' := by
        unfold compress
        simp only [Matrix.mul_assoc]

/-- The compression of a unitary matrix that preserves an orthonormal family is unitary. -/
theorem compress_mem_unitaryGroup {e : ι → X → ℝ} (he : IsOrthonormalFamily e)
    {M : Matrix X X ℂ} (hM : M ∈ unitaryGroup X ℂ) (h : Preserves e M) :
    compress e M ∈ unitaryGroup ι ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff']
  unfold Preserves at h
  have h1 : star (compress e M) = (colMatrix e)ᵀ * star M * colMatrix e := by
    have hJ : (colMatrix e)ᵀᴴ = colMatrix e := by
      ext x i
      simp [Matrix.conjTranspose_apply]
    unfold compress
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_colMatrix, hJ, ← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc]
  have h2 : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.1 hM
  calc star (compress e M) * compress e M
      = (colMatrix e)ᵀ * star M * (colMatrix e * compress e M) := by
        rw [h1]
        simp only [Matrix.mul_assoc]
    _ = (colMatrix e)ᵀ * star M * (M * colMatrix e) := by rw [h]
    _ = (colMatrix e)ᵀ * (star M * M) * colMatrix e := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, Matrix.mul_one, he.transpose_mul_self]

omit [Fintype X] [DecidableEq X] [DecidableEq ι] in
/-- The vector with the coordinates `a` in the family `e`. -/
theorem colMatrix_mulVec (e : ι → X → ℝ) (a : ι → ℂ) (x : X) :
    (colMatrix e *ᵥ a) x = ∑ i, a i * (e i x : ℂ) := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [colMatrix_apply, mul_comm]

omit [DecidableEq X] in
/-- The coordinates of a vector of the span of an orthonormal family are its inner products
with the vectors of the family. -/
theorem IsOrthonormalFamily.transpose_mulVec_colMatrix_mulVec {e : ι → X → ℝ}
    (he : IsOrthonormalFamily e) (a : ι → ℂ) : (colMatrix e)ᵀ *ᵥ (colMatrix e *ᵥ a) = a := by
  classical
  rw [Matrix.mulVec_mulVec, he.transpose_mul_self, Matrix.one_mulVec]

end JonesRep
