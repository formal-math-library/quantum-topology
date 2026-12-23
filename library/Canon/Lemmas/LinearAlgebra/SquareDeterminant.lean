/-
The squared determinant of a linear map between two based modules.
-/
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The squared determinant of a linear map between based modules

For a linear map between two free modules with finite bases indexed by different types, the
determinant is defined only after a choice of a bijection of the index types, hence only up to
sign.  Its square `det (Aᵀ A)`, for `A` the matrix of the map, needs no choice, and over an
integral domain it determines the determinant up to sign.  It is used for torsions of chain
complexes, which are defined up to sign.

* `LinearMap.sqDet`: the number `det (Aᵀ A)`.
* `LinearMap.sqDet_comp`: it is multiplicative on maps between modules of equal rank.
* `LinearMap.sqDet_of_upperTriangular`, `LinearMap.sqDet_of_lowerTriangular`: triangular maps.
* `LinearMap.det_one_add_of_isNilpotent`: `det (1 + N) = 1` for nilpotent `N`.
-/

open Matrix Module

namespace LinearMap

variable {R : Type*} [CommRing R]
  {M N P M' N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  {ι κ μ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
  (bM : Basis ι R M) (bN : Basis κ R N) (bP : Basis μ R P) (bM' : Basis ι' R M')
  (bN' : Basis κ' R N')

/-- The square of the determinant of a linear map in the bases `bM` and `bN`: the determinant of
`Aᵀ A` for the matrix `A` of the map. -/
noncomputable def sqDet (f : M →ₗ[R] N) : R :=
  ((toMatrix bM bN f)ᵀ * toMatrix bM bN f).det

omit [DecidableEq κ] in
/-- The squared determinant, computed after any bijection of the index types. -/
theorem sqDet_eq_det_sq (e : ι ≃ κ) (f : M →ₗ[R] N) :
    sqDet bM bN f = ((toMatrix bM bN f).submatrix e _root_.id).det ^ 2 := by
  rw [sqDet, pow_two]
  conv_rhs => lhs; rw [← det_transpose]
  rw [← det_mul, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]

/-- The squared determinant of an endomorphism is the square of its determinant. -/
theorem sqDet_self (f : M →ₗ[R] M) : sqDet bM bM f = LinearMap.det f ^ 2 := by
  rw [sqDet_eq_det_sq bM bM (Equiv.refl ι), Equiv.coe_refl, submatrix_id_id, det_toMatrix]

omit [DecidableEq μ] in
/-- The squared determinant is multiplicative on maps between modules of equal rank. -/
theorem sqDet_comp (e : ι ≃ κ) (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    sqDet bM bP (g ∘ₗ f) = sqDet bM bN f * sqDet bN bP g := by
  have h : toMatrix bM bP (g ∘ₗ f) =
      (toMatrix bN bP g).submatrix _root_.id e * (toMatrix bM bN f).submatrix e _root_.id := by
    rw [toMatrix_comp bM bN bP, submatrix_mul_equiv, submatrix_id_id]
  rw [sqDet_eq_det_sq bM bN e f, sqDet, h, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((toMatrix bN bP g).submatrix _root_.id e)ᵀ, det_mul, det_mul, det_transpose,
    transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    det_submatrix_equiv_self, sqDet]
  ring

/-- A map which carries the one basis bijectively to the other has squared determinant one. -/
theorem sqDet_of_apply_basis (e : ι ≃ κ) (f : M →ₗ[R] N) (h : ∀ i, f (bM i) = bN (e i)) :
    sqDet bM bN f = 1 := by
  have h' : (toMatrix bM bN f).submatrix e _root_.id = 1 := by
    ext i j
    simp [toMatrix_apply, h, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [sqDet_eq_det_sq bM bN e, h', det_one, one_pow]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
include bM bN in
/-- A linear equivalence gives a bijection of the index types of the bases. -/
theorem nonempty_index_equiv [Nontrivial R] (f : M ≃ₗ[R] N) : Nonempty (ι ≃ κ) :=
  ⟨(bM.map f).indexEquiv bN⟩

omit [DecidableEq κ] [DecidableEq κ'] in
/-- The squared determinant of a map `(x, x') ↦ (A x + B x', C x')`. -/
theorem sqDet_of_upperTriangular (e : ι ≃ κ) (e' : ι' ≃ κ') (A : M →ₗ[R] N) (B : M' →ₗ[R] N)
    (C : M' →ₗ[R] N') (f : M × M' →ₗ[R] N × N') (h : ∀ x x', f (x, x') = (A x + B x', C x')) :
    sqDet (bM.prod bM') (bN.prod bN') f = sqDet bM bN A * sqDet bM' bN' C := by
  have h' : (toMatrix (bM.prod bM') (bN.prod bN') f).submatrix (e.sumCongr e') _root_.id =
      fromBlocks ((toMatrix bM bN A).submatrix e _root_.id) ((toMatrix bM' bN B).submatrix e _root_.id) 0
        ((toMatrix bM' bN' C).submatrix e' _root_.id) := by
    ext (i | i) (j | j) <;> simp [toMatrix_apply, Basis.prod_apply, h]
  rw [sqDet_eq_det_sq _ _ (e.sumCongr e'), sqDet_eq_det_sq bM bN e,
    sqDet_eq_det_sq bM' bN' e', h', det_fromBlocks_zero₂₁, mul_pow]

omit [DecidableEq κ] [DecidableEq κ'] in
/-- The squared determinant of a map `(x, x') ↦ (A x, B x + C x')`. -/
theorem sqDet_of_lowerTriangular (e : ι ≃ κ) (e' : ι' ≃ κ') (A : M →ₗ[R] N) (B : M →ₗ[R] N')
    (C : M' →ₗ[R] N') (f : M × M' →ₗ[R] N × N') (h : ∀ x x', f (x, x') = (A x, B x + C x')) :
    sqDet (bM.prod bM') (bN.prod bN') f = sqDet bM bN A * sqDet bM' bN' C := by
  have h' : (toMatrix (bM.prod bM') (bN.prod bN') f).submatrix (e.sumCongr e') _root_.id =
      fromBlocks ((toMatrix bM bN A).submatrix e _root_.id) 0 ((toMatrix bM bN' B).submatrix e' _root_.id)
        ((toMatrix bM' bN' C).submatrix e' _root_.id) := by
    ext (i | i) (j | j) <;> simp [toMatrix_apply, Basis.prod_apply, h]
  rw [sqDet_eq_det_sq _ _ (e.sumCongr e'), sqDet_eq_det_sq bM bN e,
    sqDet_eq_det_sq bM' bN' e', h', det_fromBlocks_zero₁₂, mul_pow]

/-- The determinant of `1 + f` is one for a nilpotent endomorphism `f`. -/
theorem det_one_add_of_isNilpotent [IsDomain R] {f : Module.End R M} (hf : IsNilpotent f)
    (b : Basis ι R M) : LinearMap.det (1 + f) = 1 := by
  have : Module.Finite R M := Module.Finite.of_basis b
  have : Module.Free R M := Module.Free.of_basis b
  have h := congrArg (Polynomial.eval 1) hf.neg.charpoly_eq_X_pow_finrank
  rw [← charpoly_toMatrix (-f) b, Matrix.eval_charpoly] at h
  rw [← det_toMatrix b]
  simpa [map_add, map_neg] using h

/-- Two maps in opposite directions which compose to an automorphism of determinant one have
inverse squared determinants. -/
theorem sqDet_mul_sqDet (e : ι ≃ κ) (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (h : LinearMap.det (g ∘ₗ f) = 1) : sqDet bM bN f * sqDet bN bM g = 1 := by
  rw [← sqDet_comp bM bN bM e g f, sqDet_self, h, one_pow]

end LinearMap
