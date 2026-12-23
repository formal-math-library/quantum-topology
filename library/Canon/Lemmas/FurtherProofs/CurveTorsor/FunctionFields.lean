/-
Function fields of affine curves and their finite extensions.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.Norms
import Canon.Lemmas.RingTheory.FibrePrime
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Function fields of curves

The field of fractions of a smooth affine curve is the function field of a curve, and so is each
finite extension of such a field. Hence the norms between these extensions are surjective.

## Main results

* `CurveTorsor.isCurveField_of_isDedekindDomain`
* `CurveTorsor.isCurveField_of_finiteDimensional`
* `CurveTorsor.norm_intermediateField_surjective`
-/

open CurveField

namespace CurveTorsor

/-- The field of fractions of a smooth affine curve is the function field of a curve. -/
theorem isCurveField_of_isDedekindDomain {k A : Type*} (K : Type*) [Field k] [CommRing A]
    [Algebra k A] [IsDedekindDomain A] [Algebra.FiniteType k A] (hA : ¬ IsField A) [Field K]
    [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] : IsCurveField k K := by
  have : Algebra.EssFiniteType A K := .of_isLocalization K (nonZeroDivisors A)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2
    (IsFractionRing.injective A K)
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have h := lift_trdeg_add_eq k A K
  rw [trdeg_eq_zero (R := A), Cardinal.lift_zero, add_zero] at h
  have h1 : Algebra.trdeg k A = 1 := by
    refine (Algebra.FiniteType.trdeg_le_one_of_krullDimLE_one k A).antisymm
      (Cardinal.one_le_iff_ne_zero.2 fun h0 => hA ?_)
    have := trdeg_eq_zero_iff.1 h0
    exact isField_of_isIntegral_of_isField' (R := k) (Field.toIsField k)
  exact { toEssFiniteType := .comp k A K, trdeg_eq_one := by simpa [h1] using h.symm }

/-- A finite extension of the function field of a curve is the function field of a curve. -/
theorem isCurveField_of_finiteDimensional (k : Type*) {K F : Type*} [Field k] [Field K]
    [Algebra k K] [IsCurveField k K] [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
    [FiniteDimensional K F] : IsCurveField k F where
  toEssFiniteType := .comp k K F
  trdeg_eq_one := by
    have h := lift_trdeg_add_eq k K F
    rw [trdeg_eq_zero (R := K), IsCurveField.trdeg_eq_one (k := k)] at h
    simpa using h.symm

/-- **Norms between finite extensions of the function field of a curve are surjective.** -/
theorem norm_intermediateField_surjective (k : Type*) {K E : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] [IsCurveField k K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (F : IntermediateField K E) : Function.Surjective (Algebra.norm F : E → F) := by
  let : Algebra k F := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K F := .of_algebraMap_eq fun _ => rfl
  have := isCurveField_of_finiteDimensional k (K := K) (F := F)
  exact norm_surjective k

end CurveTorsor
