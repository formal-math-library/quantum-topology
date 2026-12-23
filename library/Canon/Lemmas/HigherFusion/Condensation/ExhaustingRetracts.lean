/-
Maps that exhaust their target by condensates, in the homotopy category.
-/
import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.SharedLemmasB.HomotopyCategoryCondensations
import Mathlib.CategoryTheory.Retract

/-!
# Exhaustion by condensates in the homotopy category

A condensation in an `(∞, 1)`-category is a retraction in its homotopy category.  So the objects of
the target of a functor are condensates of images exactly when they are retracts of images there, as
the objects of an idempotent completion are.

## Main results

* `HigherFusion.Condensation.condenses_iff_nonempty_retract`
* `HigherFusion.Condensation.condensatesExhaust_iff_nonempty_retract`
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie SharedLemmasB

namespace HigherFusion.Condensation

variable {C K : NUpleSimplicialSpace.{u} 1}

/-- An object of a complete Segal space condenses onto its retracts in the homotopy category. -/
theorem condenses_iff_nonempty_retract (hK : IsCompleteNFoldSegal K) (x y : K.Obj) :
    Condenses K x y ↔
      Nonempty (Retract (⟨y⟩ : FirstHoCat K (isSegalSpace_zeroSlice hK.1)) ⟨x⟩) := by
  refine ((presents_firstHoCat.{u} (isSegalSpace_zeroSlice hK.1)).condenses_iff hK.1
    (fun k => hK.2.1 k.unop) ⟨⟨x⟩⟩ ⟨⟨y⟩⟩).trans ⟨?_, ?_⟩
  · rintro ⟨f, g, ⟨⟨e⟩⟩⟩
    exact ⟨⟨g.down, f.down, congrArg ULift.down e⟩⟩
  · rintro ⟨r⟩
    exact ⟨⟨r.r⟩, ⟨r.i⟩, ⟨⟨congrArg ULift.up r.retract⟩⟩⟩

/-- **Exhaustion by condensates**: the images of a map to a complete Segal space condense onto all
objects exactly when every object is a retract of an image in the homotopy category. -/
theorem condensatesExhaust_iff_nonempty_retract (hK : IsCompleteNFoldSegal K) (f : C ⟶ K) :
    CondensatesExhaust f ↔ ∀ z : FirstHoCat K (isSegalSpace_zeroSlice hK.1),
      ∃ x : C.Obj, Nonempty (Retract z ⟨objMap f x⟩) :=
  ⟨fun hf z => (hf z.obj).imp fun _ => (condenses_iff_nonempty_retract hK _ _).1,
    fun hf z => (hf ⟨z⟩).imp fun _ => (condenses_iff_nonempty_retract hK _ _).2⟩

end HigherFusion.Condensation
