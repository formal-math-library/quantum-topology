/-
Words all of whose weights are in a given range.
-/
import Canon.Bicategory.Presented.Diagram

/-!
# Words in range

Let a type of letters act on a type of weights and let a predicate single out the weights in
range.  A word read from a weight is in range if all the weights that it meets are, as the words
of `gl_m` that are kept by a foamation, whose weights are `n`-bounded.

* `FoamCat.Translation.Good`: a word through weights in range.
* `FoamCat.Translation.good_append`: concatenations.
-/

universe u₁ u₂

open PresentedBicategory

namespace FoamCat.Translation

variable {X : Type u₁} {L : Type u₂} {act : L → X → X} (P : X → Prop)

/-- All the weights met by the word from `a` are in range. -/
def Good : List L → X → Prop
  | [], a => P a
  | l :: x, a => Good x a ∧ P (act l (wordAct act x a))

variable {P}

/-- A word in range starts in range. -/
theorem Good.source {a : X} : ∀ {x : List L}, Good (act := act) P x a → P a
  | [], h => h
  | _ :: _, h => Good.source h.1

/-- A word in range ends in range. -/
theorem Good.target {a : X} : ∀ {x : List L}, Good (act := act) P x a → P (wordAct act x a)
  | [], h => h
  | _ :: _, h => h.2

/-- A concatenation is in range exactly when both parts are. -/
theorem good_append {a : X} (y : List L) :
    ∀ x : List L, Good (act := act) P (x ++ y) a ↔
      Good (act := act) P y a ∧ Good (act := act) P x (wordAct act y a)
  | [] => ⟨fun h => ⟨h, h.target⟩, fun h => h.1⟩
  | l :: x => by
    simp only [List.cons_append, Good, good_append y x, wordAct_append, and_assoc]

end FoamCat.Translation
