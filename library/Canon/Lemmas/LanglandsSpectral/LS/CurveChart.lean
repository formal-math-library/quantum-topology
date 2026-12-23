import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineSections
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Integral
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint
import Canon.Lemmas.LanglandsSpectral.LS.DerivationFlat
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.EtaleCoordinate
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic
import Mathlib.RingTheory.RingHom.Etale

/-!
# Charts of a curve over an algebraically closed field

Over an algebraically closed field `K` the functions on a chart of the curve form a Dedekind
domain, and the vector field dual to an étale coordinate vanishes at no point: at each point the
coordinate minus its value vanishes and has derivative one.

## Main results

* `LanglandsSpectral.isDedekindDomain_chart₀`, `LanglandsSpectral.isDedekindDomain_chart₁`.
* `LanglandsSpectral.exists_derivation_ne_zero`: the vector field.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands.Picard ClassicalLanglands.CurveBridge Polynomial
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type u} [Field k] (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]

/-- **An étale coordinate has a vector field that vanishes at no point over an algebraically
closed field.** -/
theorem exists_derivation_ne_zero {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (φ : k[X] →ₐ[k] A) (hφ : φ.toRingHom.Etale) :
    ∃ D : Derivation k A A, ∀ m : Ideal (K ⊗[k] A), m.IsMaximal →
      ∃ t ∈ m, baseDerivation K D t ∉ m := by
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale k[X] A := hφ
  obtain ⟨D, hD, -⟩ := DerivedGeometry.DeRhamLine.existsUnique_derivation_coordinate (k := k)
    (B := A)
  refine ⟨D, fun m hm => ?_⟩
  let _ : Field (K ⊗[k] A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType K (K ⊗[k] A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  have : Module.Finite K (K ⊗[k] A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
    (K := K ⊗[k] A ⧸ m)).2 (Ideal.Quotient.mk m (1 ⊗ₜ algebraMap k[X] A X))
  refine ⟨1 ⊗ₜ algebraMap k[X] A X - c ⊗ₜ 1, ?_, ?_⟩
  · refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [map_sub, sub_eq_zero, ← hc]
    rfl
  · rw [map_sub, baseDerivation_tmul, baseDerivation_tmul, hD, Derivation.map_one_eq_zero,
      TensorProduct.tmul_zero, sub_zero]
    exact fun h => hm.ne_top ((Ideal.eq_top_iff_one m).2 h)

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The functions on an affine open of the curve over `K` form a Dedekind domain. -/
theorem isDedekindDomain_of_ringEquiv_sections (C : TwoChartCover X.hom) {B : Type u} [CommRing B]
    {U : (X ⊗ specOver k K).left.Opens} (hU : IsAffineOpen U) (e : B ≃+* Γ(_, U))
    [IsDomain B] : IsDedekindDomain B := by
  have : IsIntegral (X ⊗ specOver k K).left := (C.model K).isIntegral
  have hst : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{u} 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  have : SmoothOfRelativeDimension 1 (snd X (specOver k K)).left :=
    hst.of_isPullback (IsPullback.of_hasPullback X.hom (specOver k K).hom) inferInstance
  have : IsProper (snd X (specOver k K)).left :=
    inferInstanceAs (IsProper (Limits.pullback.snd X.hom (specOver k K).hom))
  have : Nonempty U := by
    have := e.symm.toMulEquiv.isDomain B
    obtain ⟨y⟩ := (inferInstance : Nonempty (PrimeSpectrum Γ(_, U)))
    exact ⟨⟨_, hU.range_fromSpec.le (Set.mem_range_self y)⟩⟩
  have := isDedekindDomain_of_isAffineOpen (snd X (specOver k K)).left hU
  have : IsDedekindRing B :=
    { isNoetherianRing_of_ringEquiv _ e.symm, Ring.DimensionLEOne.of_ringEquiv e,
      IsIntegrallyClosed.of_equiv e.symm with }
  exact {}

/-- The functions on the first chart over `K` form a Dedekind domain. -/
theorem isDedekindDomain_chart₀ (C : TwoChartCover X.hom) :
    IsDedekindDomain (K ⊗[k] C.toTwoChartCurve.A₀) :=
  have := C.toTwoChartCurve.isDomain₀ (K := K)
  isDedekindDomain_of_ringEquiv_sections K C (C.model K).isAffineOpen₀ (C.model K).e₀

/-- The functions on the second chart over `K` form a Dedekind domain. -/
theorem isDedekindDomain_chart₁ (C : TwoChartCover X.hom) :
    IsDedekindDomain (K ⊗[k] C.toTwoChartCurve.A₁) :=
  have := C.toTwoChartCurve.isDomain₁ (K := K)
  isDedekindDomain_of_ringEquiv_sections K C (C.model K).isAffineOpen₁ (C.model K).e₁

end LanglandsSpectral
