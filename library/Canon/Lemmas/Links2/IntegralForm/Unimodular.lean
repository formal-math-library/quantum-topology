/-
Unimodular integral forms and the determinants of their Gram matrices.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Unimodular forms by determinants

A bilinear form over a commutative ring is a bijection of a free module onto its dual exactly when
the determinant of its Gram matrix in a basis is a unit.
-/

namespace Published2.IntegralForm

open Matrix Module

/-- A bilinear form on a free module with a finite basis is a bijection onto the dual module exactly
when the determinant of its Gram matrix is a unit. -/
theorem bijective_iff_isUnit_det_toMatrix {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype ι] [DecidableEq ι] (b : Basis ι R V) (B : LinearMap.BilinForm R V) :
    Function.Bijective B ↔ IsUnit (LinearMap.BilinForm.toMatrix b B).det := by
  have h : LinearMap.toMatrix b b.dualBasis B = (LinearMap.BilinForm.toMatrix b B)ᵀ := by
    ext i j
    simp [LinearMap.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
  rw [← det_transpose, ← h]
  constructor
  · intro hB
    exact (LinearEquiv.ofBijective B hB).isUnit_det b b.dualBasis
  · intro hB
    exact (LinearEquiv.ofIsUnitDet hB).bijective

/-- The form on `ι → R` with the Gram matrix `M` is a bijection onto the dual module exactly when
the determinant of `M` is a unit. -/
theorem bijective_toBilin'_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) : Function.Bijective (Matrix.toBilin' M) ↔ IsUnit M.det := by
  rw [bijective_iff_isUnit_det_toMatrix (Pi.basisFun R ι), LinearMap.BilinForm.toMatrix_basisFun,
    LinearMap.BilinForm.toMatrix'_toBilin']

end Published2.IntegralForm
