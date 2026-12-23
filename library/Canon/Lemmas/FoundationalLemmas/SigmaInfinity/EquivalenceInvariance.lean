import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SuspensionOfSpaces
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.ZeroSpectrum

/-!
# Extensions along the point up to natural equivalence

A functor naturally equivalent to a colimit extension of an object along the point is one, and so
a functor naturally equivalent to a suspension spectrum functor is one: both notions depend on a
functor only up to natural equivalence.

## Main results

* `FoundationalLemmas.SigmaInfinity.isColimitExtensionOfPoint_of_areNaturallyEquivalent`
* `FoundationalLemmas.SigmaInfinity.isSuspensionSpectrumFunctor_of_areNaturallyEquivalent`
-/

universe u

open CategoryTheory Simplicial SSet

namespace FoundationalLemmas.SigmaInfinity

/-- A functor naturally equivalent to a colimit extension of an object along the point is one. -/
theorem isColimitExtensionOfPoint_of_areNaturallyEquivalent {C : SSet.{u + 1}} [Quasicategory C]
    {F G : infinityCategoryOfSpaces.{u} ⟶ C} {c : C _⦋0⦌} (hF : IsColimitExtensionOfPoint F c)
    (h : InfinityCat.AreNaturallyEquivalent F G) : IsColimitExtensionOfPoint G c := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨i⟩ := hF.2
  obtain ⟨j⟩ := InfinityCat.vertexIso_app_of_areNaturallyEquivalent h kanComplexNerve.point.{u}
  exact ⟨(PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h).1 hF.1, ⟨j.symm ≪≫ i⟩⟩

/-- A functor naturally equivalent to a suspension spectrum functor is one. -/
theorem isSuspensionSpectrumFunctor_of_areNaturallyEquivalent
    {F G : infinityCategoryOfSpaces.{u} ⟶ InfinityFoundations.spectra.{u}}
    (hF : IsSuspensionSpectrumFunctor F) (h : InfinityCat.AreNaturallyEquivalent F G) :
    IsSuspensionSpectrumFunctor G := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  obtain ⟨S, hS, hF'⟩ := hF
  exact ⟨S, hS, isColimitExtensionOfPoint_of_areNaturallyEquivalent hF' h⟩

end FoundationalLemmas.SigmaInfinity
