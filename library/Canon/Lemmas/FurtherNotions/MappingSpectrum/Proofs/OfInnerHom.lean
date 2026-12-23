import Canon.InfinityCat.MappingSpectrum
import Canon.InfinityCat.TensoredMappingObject
import Canon.Lemmas.FurtherNotions.MappingSpectrum.Proofs.Exact
import Canon.Lemmas.FurtherNotions.MappingSpectrum.Proofs.UnitClassified

/-!
# The relative inner Hom of a stable infinity-category is its mapping spectrum functor

Let spectra act on a stable infinity-category `C`, with the sphere as unit.  The relative inner Hom
of the action is exact in each variable, and the maps from the sphere to its values are the maps of
`C`.  So it is a mapping spectrum functor.

See more: Gaitsgory–Rozenblyum, Chapter 1, Sections 3.6.1, 6.2.6 and 7.2.

## Main results

* `FurtherNotions.isMappingSpectrumFunctor_of_isRelativeInnerHom`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace FurtherNotions

open InfinityFoundations InfinityCat

/-- **The relative inner Hom of the action of spectra on a stable ∞-category is its mapping
spectrum functor.** -/
theorem isMappingSpectrumFunctor_of_isRelativeInnerHom {C : SSet.{w + 1}}
    (hC : IsStableCategory C) {L : kanComplexNerve.{w} ⟶ spectra.{w}}
    (hL : IsLeftAdjoint L omegaInfinity.{w}) {a : spectra.{w} ⊗ C ⟶ C} {η : C ⊗ Δ[1] ⟶ C}
    (ha : PreservesColimitsInEachVariable.{w} a)
    (hη : IsUnitConstraint (L.app (op ⦋0⦌) kanComplexNerve.point.{w}) a η)
    {m : C.op ⊗ C ⟶ spectra.{w}} (hm : IsRelativeInnerHom a m) : IsMappingSpectrumFunctor m := by
  have := hC.quasicategory
  have : Quasicategory spectra.{w} := quasicategory_spectra
  obtain ⟨v, -, -, hv⟩ := hL
  obtain ⟨e, -, he⟩ := hv kanComplexNerve.point.{w}
  have hk := isClassifiedBySpaces_of_isRelativeInnerHom hm ⟨η, hη⟩ he
  obtain ⟨h₁, h₂⟩ := isRightExact_of_isRelativeInnerHom hC ha hk hm
  exact ⟨h₁, h₂, hC, hk⟩

end FurtherNotions
