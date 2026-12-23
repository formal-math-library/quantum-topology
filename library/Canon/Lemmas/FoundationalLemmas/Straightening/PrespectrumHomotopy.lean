import Canon.Lemmas.FoundationalLemmas.PrespectrumSuspension
import Canon.Lemmas.StableHomotopy.Basic
import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# Prespectra as a model of the stable homotopy category

Prespectra, localised at the maps that are isomorphisms on all stable homotopy groups, give `ho S`:
the composite `Prespectrum ⥤ S ⥤ ho S` is a localization. Strict maps of prespectra are thus the
maps of a model; the maps of `ho S` are obtained from them by inverting stable equivalences.

## Main results

* `isLocalization_toHomotopyCategory`: `Prespectrum ⥤ ho S` is that localization.
-/

universe u

open CategoryTheory

noncomputable section

namespace FoundationalLemmas.Straightening

/-- The stable equivalences of prespectra: the isomorphisms on all `π_n`. -/
def stableEquivalences : MorphismProperty Prespectrum.{u} :=
  SequentialSpectrum.weakEquivalences.{u}.inverseImage toSequentialSpectrum

/-- Prespectra and sequential spectra are equivalent. -/
instance : (toSequentialSpectrum.{u}).IsEquivalence :=
  prespectrumEquivSequentialSpectrum.{u}.isEquivalence_functor

/-- `Prespectrum ⥤ ho S` is the localization at the stable equivalences. -/
theorem isLocalization_toHomotopyCategory :
    (toSequentialSpectrum.{u} ⋙ SequentialSpectrum.toHomotopyCategory).IsLocalization
      stableEquivalences.{u} := by
  refine Functor.IsLocalization.of_equivalence_source SequentialSpectrum.toHomotopyCategory
    SequentialSpectrum.weakEquivalences _ stableEquivalences
    prespectrumEquivSequentialSpectrum.symm ?_
    (fun X Y f hf => MorphismProperty.Q_inverts SequentialSpectrum.weakEquivalences _ hf)
    (Iso.refl _)
  intro X Y f hf
  exact MorphismProperty.le_isoClosure _ _ hf

end FoundationalLemmas.Straightening
