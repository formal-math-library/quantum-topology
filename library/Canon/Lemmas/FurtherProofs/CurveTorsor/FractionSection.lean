/-
Sections of torsors over open subsets of an affine curve.
-/
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.FurtherProofs.CurveTorsor.CommonDenominator

/-!
# Sections from points over the function field

A torsor on a smooth affine curve over an algebraically closed field that has a point over the
function field has a section over a non-empty open set.

## Main results

* `CurveTorsor.exists_section_away_of_fractionRing`
-/

noncomputable section

open HopfAlgebra

universe u

namespace CurveTorsor

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing A] [Algebra k A] [IsDedekindDomain A] (T : AffineTorsor k H A)

/-- A torsor on a smooth affine curve over an algebraically closed field with a point over the
function field has a section over a non-empty open set. -/
theorem exists_section_away_of_fractionRing (K : Type u) [Field K] [IsAlgClosed K] [Algebra K A]
    [Algebra.FiniteType K A] (h : ¬ IsField A → Nonempty (T.A →ₐ[A] FractionRing A)) :
    ∃ b : A, b ≠ 0 ∧ Nonempty (T.A →ₐ[A] Localization.Away b) := by
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  have := T.isTorsor.finitePresentation
  by_cases hA : IsField A
  · have := T.isTorsor.faithfullyFlat
    have := Module.FaithfullyFlat.rTensor_nontrivial A T.A A
    have : Nontrivial T.A := (TensorProduct.lid A T.A).symm.toEquiv.nontrivial
    let _ : Algebra K T.A := ((algebraMap A T.A).comp (algebraMap K A)).toAlgebra
    have : IsScalarTower K A T.A := .of_algebraMap_eq fun _ => rfl
    have : Algebra.FiniteType K T.A := .trans (S := A) inferInstance inferInstance
    obtain ⟨p⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := K) (B := T.A)
    have hk : Function.Surjective (algebraMap K A) := by
      let := hA.toField
      have : Module.Finite K A := finite_of_finite_type_of_isJacobsonRing K A
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
    refine ⟨1, one_ne_zero, ⟨(Algebra.ofId A _).comp
      { (algebraMap K A).comp p.toRingHom with commutes' := fun a => ?_ }⟩⟩
    obtain ⟨c, rfl⟩ := hk a
    exact congrArg (algebraMap K A)
      ((congrArg p (IsScalarTower.algebraMap_apply K A T.A c).symm).trans (p.commutes c))
  · exact (h hA).elim exists_algHom_away

end CurveTorsor

end
