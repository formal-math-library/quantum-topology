import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# Group-like associators

A Drinfeld associator with the parameter `1` gives a group-like associator of the chord diagrams on
three strands, and such series exist over every field of characteristic zero.

## Main results

* `FurtherNotions.BracketedIntegral.isGroupLike_associatorOfSeries`: group-like series.
* `FurtherNotions.BracketedIntegral.exists_isAssociator_isGroupLike`: group-like associators exist.
-/

open StrandChord
open FreeAlgebra (gradedPart)

namespace FurtherNotions.BracketedIntegral

/-- A group-like series gives a group-like element of the chord diagrams on three strands. -/
theorem isGroupLike_associatorOfSeries {R : Type*} [CommRing R]
    {φ : GradedCompletion (gradedPart R (Fin 2))} (hφ : Associator.IsGroupLike φ) :
    IsGroupLike (associatorOfSeries R φ) :=
  ⟨CompletedChordAlgebra.component_zero_evalChords R 1 hφ.component_zero,
    CompletedChordAlgebra.isComulSquare_evalChords R 1 hφ⟩

/-- **Group-like associators exist** over every field of characteristic zero. -/
theorem exists_isAssociator_isGroupLike (K : Type*) [Field K] [Algebra ℚ K] :
    ∃ Φ : CompletedChordAlgebra K (Fin 3), IsAssociator K Φ ∧ IsGroupLike Φ := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra K
  exact ⟨associatorOfSeries K φ, isAssociator_evalChords hφ,
    isGroupLike_associatorOfSeries hφ.groupLike⟩

end FurtherNotions.BracketedIntegral
