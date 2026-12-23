import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.HigherFusion.Condensation.FreeModels

/-!
# The walking condensation exists

The presentation of the walking condensation has a free model, so condensation completeness
quantifies over a nonempty family of walking condensations.

## Main results

* `HigherFusion.exists_walkingCondensation`: the walking condensation exists.
-/

universe u

open CategoryTheory

namespace HigherFusion

open HigherCat

/-- The walking condensation exists, so condensation completeness quantifies over something. -/
theorem exists_walkingCondensation (n : ℕ) :
    ∃ (R : NUpleSimplicialSpace.{u} n) (i : condensationPresentation.{u} n ⟶ R), IsFreeOn i :=
  exists_isFreeOn _

end HigherFusion
