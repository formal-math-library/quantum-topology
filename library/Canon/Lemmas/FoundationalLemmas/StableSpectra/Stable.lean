import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.InfinityCat.Stable.LoopCriterion
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.LoopShift
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumObjectsLimits
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.ZeroSpectrum

/-!
# Spectra form a stable ∞-category with finite colimits

Spectrum objects of pointed spaces have a zero object and fibres, both taken vertex by vertex, and
invertible loops, so they form a stable ∞-category (Lurie, *Higher algebra*, Corollary 1.4.2.17),
and a stable ∞-category has all finite colimits.

## Main results

* `FoundationalLemmas.StableSpectra.isStableCategory`
* `FoundationalLemmas.StableSpectra.hasFiniteColimits`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityFoundations (spectra)

namespace FoundationalLemmas.StableSpectra

/-- **Spectra form a stable ∞-category.** -/
theorem isStableCategory : IsStableCategory spectra.{u} := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (pointedObjectCategory infinityCategoryOfSpaces.{u} : SSet.{u + 1}) :=
    fullSubcomplex_isQuasicategory _
  have hX := InfinityCat.exists_isFinalCone_pointedObject
    SigmaInfinity.exists_isFinalCone_spaces_cospan.{u} ⟨_, SSet.isHomTerminal_pt⟩
  have h₀ : ∃ z, IsZeroVertex
      (pointedObjectCategory infinityCategoryOfSpaces.{u} : SSet.{u + 1}) z :=
    ⟨_, InfinityCat.isZeroVertex_constPointedObject SSet.isHomTerminal_pt⟩
  have : Quasicategory spectra.{u} := InfinityFoundations.quasicategory_spectra
  exact InfinityCat.isStableCategory_of_loop
    (InfinityFoundations.spectra.objects.exists_isZeroVertex h₀)
    (fun f => InfinityFoundations.spectra.objects.exists_fibreSquare hX h₀ f)
    (InfinityFoundations.spectra.objects.isEquivalence_loopFirstCorner
      (InfinityFoundations.exists_loopSquare h₀ hX))

/-- **Spectra have all finite colimits.** -/
theorem hasFiniteColimits : SSet.HasFiniteColimits spectra.{u} :=
  have : Quasicategory spectra.{u} := InfinityFoundations.quasicategory_spectra
  InfinityCat.hasFiniteColimits_of_stable isStableCategory

end FoundationalLemmas.StableSpectra
