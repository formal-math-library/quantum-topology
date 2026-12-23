/-
The determinant of a bilinear form in an orthonormal basis does not depend on the basis.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The determinant of a bilinear form in an orthonormal basis

For a bilinear form `B` on a finite-dimensional real inner product space the matrix
`(B (b i) (b j))` depends on the orthonormal basis `b`, but its determinant does not: two such
matrices differ by conjugation with an orthogonal matrix, of determinant `± 1`. For a
symplectic form this determinant is the square of the Pfaffian, that is of the density of the
Liouville volume.

## Main results

* `OrthonormalBasis.det_bilin_eq`: the determinant of `(B (b i) (b j))` is the same for all
  orthonormal bases `b`, also when they are indexed by different types.
-/

open Module

/-- The determinant of the matrix `(B (b i) (b j))` of a bilinear form on a real inner product
space is the same for all orthonormal bases `b`. -/
theorem OrthonormalBasis.det_bilin_eq {ι ι' E : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E)
    (b' : OrthonormalBasis ι' ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    Matrix.det (Matrix.of fun i j => B (b' i) (b' j)) =
      Matrix.det (Matrix.of fun i j => B (b i) (b j)) := by
  classical
  let e : ι ≃ ι' := b.toBasis.indexEquiv b'.toBasis
  let c : OrthonormalBasis ι ℝ E := b'.reindex e.symm
  have h1 : Matrix.det (Matrix.of fun i j => B (b' i) (b' j)) =
      Matrix.det (Matrix.of fun i j => B (c i) (c j)) := by
    rw [← Matrix.det_submatrix_equiv_self e (Matrix.of fun i j => B (b' i) (b' j))]
    congr 1
    ext i j
    simp [c, OrthonormalBasis.reindex_apply]
  have h2 : (Matrix.of fun i j => B (c i) (c j)) = (b.toBasis.toMatrix c.toBasis).transpose *
      (Matrix.of fun i j => B (b i) (b j)) * b.toBasis.toMatrix c.toBasis := by
    have h := LinearMap.toMatrix₂_mul_basis_toMatrix (b₁ := b.toBasis) (b₂ := b.toBasis)
      c.toBasis c.toBasis B
    rw [show (Matrix.of fun i j => B (b i) (b j)) = LinearMap.toMatrix₂ b.toBasis b.toBasis B
      from by ext i j; simp [LinearMap.toMatrix₂_apply], h]
    ext i j
    simp [LinearMap.toMatrix₂_apply]
  have h3 : (b.toBasis.toMatrix c.toBasis).det ^ 2 = 1 := by
    have h := b.det_to_matrix_orthonormalBasis_real c
    rw [Basis.det_apply] at h
    rcases h with h | h
    · rw [show (⇑c.toBasis : ι → E) = ⇑c from c.coe_toBasis, h]; norm_num
    · rw [show (⇑c.toBasis : ι → E) = ⇑c from c.coe_toBasis, h]; norm_num
  rw [h1, h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  linear_combination (Matrix.det (Matrix.of fun i j => B (b i) (b j))) * h3
