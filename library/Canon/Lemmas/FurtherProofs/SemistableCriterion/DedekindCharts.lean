/-
The charts of a curve over an algebraically closed field are Dedekind domains.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineSections
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Integral
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint

/-!
# Charts of a curve as Dedekind domains

The functions on the two charts of a smooth projective curve form Dedekind domains, also after an
extension of the ground field to an algebraically closed field.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.isSmoothProjectiveCurve_snd`: the extended curve.
* `ClassicalLanglands.Picard.TwoChartCover.isDedekindDomain₀`, `..isDedekindDomain₁`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory TensorProduct
open ClassicalLanglands.CurveBridge

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) (K : Type u) [Field K] [IsAlgClosed K]
  [Algebra k K]

include C in
/-- The curve over `K` is a smooth projective curve. -/
theorem isSmoothProjectiveCurve_snd : IsSmoothProjectiveCurve (snd X (specOver k K)).left := by
  have : IsIntegral (X ⊗ specOver k K).left := (C.model K).isIntegral
  have hst : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{u} 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  have : SmoothOfRelativeDimension 1 (snd X (specOver k K)).left :=
    hst.of_isPullback (IsPullback.of_hasPullback X.hom (specOver k K).hom) inferInstance
  have : IsProper (snd X (specOver k K)).left :=
    inferInstanceAs (IsProper (Limits.pullback.snd X.hom (specOver k K).hom))
  exact { connectedSpace := inferInstance }

include C in
/-- The functions on an affine open part of the curve over `K` form a Dedekind domain. -/
theorem isDedekindDomain_of_ringEquiv {B : Type u} [CommRing B] [IsDomain B]
    {U : (X ⊗ specOver k K).left.Opens} (hU : IsAffineOpen U) (e : B ≃+* Γ(_, U)) :
    IsDedekindDomain B := by
  have := C.isSmoothProjectiveCurve_snd K
  have := isIntegral (snd X (specOver k K)).left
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
theorem isDedekindDomain₀ : IsDedekindDomain (K ⊗[k] C.toTwoChartCurve.A₀) :=
  have := C.toTwoChartCurve.isDomain₀ (K := K)
  C.isDedekindDomain_of_ringEquiv K (C.model K).isAffineOpen₀ (C.model K).e₀

/-- The functions on the second chart over `K` form a Dedekind domain. -/
theorem isDedekindDomain₁ : IsDedekindDomain (K ⊗[k] C.toTwoChartCurve.A₁) :=
  have := C.toTwoChartCurve.isDomain₁ (K := K)
  C.isDedekindDomain_of_ringEquiv K (C.model K).isAffineOpen₁ (C.model K).e₁

end ClassicalLanglands.Picard.TwoChartCover
