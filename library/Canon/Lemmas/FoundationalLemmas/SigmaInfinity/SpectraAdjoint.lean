import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.BoundedSpectrumDiagrams
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.LeftAdjoint
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SolutionSet
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesFillers
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesLimits

/-!
# The left adjoint of `Ω^∞` exists

Spaces have small limits and small fillers, and spectrum diagrams of spaces have small
subdiagrams around small families of simplices.  So `Ω^∞`, from spectra to spaces, has a left
adjoint, which preserves small colimits (Lurie, *Higher algebra*, Proposition 1.4.4.4).

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_isLeftAdjoint_preservesSmallColimits`
-/

universe u

open CategoryTheory SSet Simplicial

namespace FoundationalLemmas.SigmaInfinity

/-- **`Ω^∞` has a left adjoint, which preserves small colimits.** -/
theorem exists_isLeftAdjoint_preservesSmallColimits :
    ∃ L : infinityCategoryOfSpaces.{u} ⟶ InfinityFoundations.spectra.{u},
      InfinityCat.IsLeftAdjoint L InfinityFoundations.omegaInfinity ∧
        PreservesSmallColimits.{u} L := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory InfinityFoundations.spectra.{u} := InfinityFoundations.quasicategory_spectra
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_omegaInfinity.{u}
    (exists_isFinalCone_spaces_of_cospans exists_isFinalCone_spaces_cospan) hasSmallFillers_spaces
    (exists_solutionSet_omegaInfinity exists_isFinalCone_spaces_cospan
      exists_bounded_spectrumDiagrams)
  exact ⟨L, hL, preservesSmallColimits_of_isLeftAdjoint hL⟩

end FoundationalLemmas.SigmaInfinity
