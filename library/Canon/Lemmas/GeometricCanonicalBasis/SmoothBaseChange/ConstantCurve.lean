/-
Extension of the constants of an affine curve.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.CurveClasses
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Extension of the constants of a curve

An affine curve over an algebraically closed field stays a curve if the constants are extended.
-/

universe u

open TensorProduct nonZeroDivisors CurveField

namespace ComparisonTheorems.GeometricCanonicalBasis

variable (k K R : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CommRing R]
  [IsDomain R] [Algebra k R]

/-- Extensions of the constants of an affine curve are affine curves. -/
theorem isCurveField_fractionRing_tensorProduct [IsCurveField k (FractionRing R)] :
    haveI := isDomain_tensorProduct k K R
    IsCurveField K (FractionRing (K ⊗[k] R)) := by
  have := isDomain_tensorProduct k K R
  let M := R⁰.map (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R)
  let i : K ⊗[k] R →ₐ[K] K ⊗[k] FractionRing R :=
    Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom k R (FractionRing R))
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K (K ⊗[k] R) (K ⊗[k] FractionRing R) :=
    .of_algebraMap_eq' i.comp_algebraMap.symm
  have : IsLocalization M (K ⊗[k] FractionRing R) :=
    IsLocalization.tensorProduct_tensorProduct_right k K R⁰ (FractionRing R)
      (RingHom.ext fun r => Algebra.TensorProduct.map_tmul ..)
  let L := FractionRing (K ⊗[k] R)
  have hM : ∀ y : M, IsUnit (algebraMap (K ⊗[k] R) L y) := by
    rintro ⟨_, r, hr, rfl⟩
    refine .mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (K ⊗[k] R) L)).2 ?_)
    exact (map_ne_zero_iff _ (Algebra.TensorProduct.includeRight_injective
      (algebraMap k K).injective)).2 (nonZeroDivisors.ne_zero hr)
  let := (IsLocalization.lift (S := K ⊗[k] FractionRing R) hM).toAlgebra
  have : IsScalarTower (K ⊗[k] R) (K ⊗[k] FractionRing R) L :=
    .of_algebraMap_eq' (IsLocalization.lift_comp hM).symm
  have : IsFractionRing (K ⊗[k] FractionRing R) L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M _ _
  have : IsScalarTower K (K ⊗[k] FractionRing R) L := .to₁₃₄ K (K ⊗[k] R) _ L
  let r : FractionRing R →ₐ[k] K ⊗[k] FractionRing R := Algebra.TensorProduct.includeRight
  let : Algebra (FractionRing R) L := ((algebraMap _ L).comp r.toRingHom).toAlgebra
  have : IsScalarTower k (K ⊗[k] FractionRing R) L := .to₁₃₄ k K _ L
  have : IsScalarTower k (FractionRing R) L := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k (K ⊗[k] FractionRing R) L c).trans
      congr(algebraMap _ L $((r.commutes c).symm))
  exact (Descent.isConstantExtension_of_isFractionRing k (FractionRing R) K L
    fun _ => rfl).isCurveField

end ComparisonTheorems.GeometricCanonicalBasis
