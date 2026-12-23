import Canon.Lemmas.FoundationalLemmas.LocalizationExistence
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Detection
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.SplitMono

/-!
# A localization that leaves a split monomorphism alone

The self maps of the natural numbers have a localization at the identities in which the
successor, which has a left inverse, is not invertible.

## Main results

* `FoundationalLemmas.LocalizationFibre.exists_localization_selfMap`
-/

open CategoryTheory Simplicial SSet

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

/-- A split monomorphism outside `W` is not inverted. -/
theorem exists_localization_selfMap :
    ∃ L : SymmetricMonoidalLocalization selfMapProj IsDegenerateEdge,
      ¬ L.total.IsInvertibleEdge (L.loc.app _ succEdge) := by
  have : Quasicategory selfMapTotal :=
    quasicategory_of_innerFibrations_finPointedNerve _ innerFibrations_selfMapProj
  obtain ⟨L⟩ := nonempty_symmetricMonoidalLocalization selfMapProj IsDegenerateEdge
  exact ⟨L, fun h => not_isInvertibleEdge_succEdge (isInvertibleEdge_app_of_loc L (𝟙 _)
    (fun _ => isInvertibleEdge_of_isTensorWeakEquivalence_selfMap) h)⟩

end FoundationalLemmas.LocalizationFibre
