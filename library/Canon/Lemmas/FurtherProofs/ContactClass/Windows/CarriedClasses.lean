/-
Moves that lead along given sets carry classes.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.CarriedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Relation

/-!
# Moves along windows carry classes

A sequence of moves that lead along given sets carries the classes on the generators that meet
these sets.

## Main results

* `FurtherProofs.ContactClass.carriesClasses_of_reflTransGen`: the classes are carried.
-/

open Relation FloerAnalysis HeegaardFloer

namespace FurtherProofs.ContactClass

/-- Moves that lead along given sets carry the classes on the generators that meet them. -/
theorem carriesClasses_of_reflTransGen {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
    {κ : Type*} {W : κ → Set X.carrier} {n n' : FloerVertex X f s}
    (h : ReflTransGen (LeadsAlong W) n n') :
    CarriesClasses n (meeting n.diagram W) n' (meeting n'.diagram W) := by
  induction h with
  | refl => exact .of_subset subset_rfl
  | tail _ h ih =>
    obtain ⟨m, hm, hW⟩ := h
    exact ih.trans (.of_isStepMap hm hW)

end FurtherProofs.ContactClass
