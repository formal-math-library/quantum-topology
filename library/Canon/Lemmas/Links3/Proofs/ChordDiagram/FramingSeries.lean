/-
The exponential of the chord diagram with one chord, in its two versions.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Normalisation

/-!
# The exponential `exp (α Θ)` as a family of terms and as an element of the completion

The proof of the loop expansion works with `exp (α Θ)` as a family with one term for every number
of chords.  The official `ChordDiagram.expTheta` is an element of the graded completion of the
algebra of chord diagrams on a circle.  The two descriptions of the completed algebra are
isomorphic, term by term, and the isomorphism carries the one exponential to the other.

## Main results

* `equivGradedCompletion_framingSeries`: the isomorphism carries the one to the other.
* `framingSeries_apply_eq_component`: they have the same terms.
* `eq_framingSeries_iff`: a family of terms is the one exponential exactly when the element with
  these terms is the other.
-/

open ChordDiagram GradedCompletion SkeinStructure.LoopExpansion

namespace Published3.Links.FramingSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The isomorphism of the two descriptions of the completed algebra of chord diagrams on a circle
carries the family `exp (α Θ)` of the proof to the official exponential. -/
theorem equivGradedCompletion_framingSeries (α : R) :
    Space.Completed.equivGradedCompletion (framingSeries R α) = expTheta R α :=
  AlgEquiv.apply_symm_apply _ _

/-- The term with `d` chords of the family `exp (α Θ)` is that of the official exponential. -/
theorem framingSeries_apply_eq_component (α : R) (d : ℕ) :
    (framingSeries R α d : Space R 1) = component (Space.degree R 1) d (expTheta R α) := by
  rw [← equivGradedCompletion_framingSeries, Space.Completed.component_equivGradedCompletion]

/-- A family of terms is the exponential `exp (α Θ)` of the proof exactly when its terms are those
of the official exponential. -/
theorem eq_framingSeries_iff (α : R) (x : Space.Completed R 1) :
    x = framingSeries R α ↔
      ∀ d, (x d : Space R 1) = component (Space.degree R 1) d (expTheta R α) :=
  ⟨fun h d => h ▸ framingSeries_apply_eq_component α d, fun h => funext fun d =>
    Subtype.ext ((h d).trans (framingSeries_apply_eq_component α d).symm)⟩

end Published3.Links.FramingSeries
