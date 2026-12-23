import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Existence

/-!
# Free models exist

The functorial free replacement gives every presentation a free model, in particular the walking
condensation.

## Main results

* `HigherFusion.exists_isFreeOn`.
-/

universe u

open CategoryTheory

namespace HigherFusion

open HigherCat

/-- Every presentation has a free model. -/
theorem exists_isFreeOn {n : ℕ} (P : NUpleSimplicialSpace.{u} n) :
    ∃ (R : NUpleSimplicialSpace.{u} n) (i : P ⟶ R), IsFreeOn i :=
  ⟨_, _, isFreeOn_freeReplacementUnit P⟩

end HigherFusion
