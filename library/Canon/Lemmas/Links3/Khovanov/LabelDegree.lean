/-
The degree of an enhanced state after one label has been changed.
-/
import Canon.Khovanov.Basic
import Mathlib.Tactic.Ring

/-!
# The degree of an enhanced state and its labels

Changing the label of one circle of an enhanced state from `1` to `x` lowers its degree by two.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

/-- If the circle `C` is labelled `1` in an enhanced state, the degree drops by two when this label
is changed to `x`. -/
theorem qDegree_update_true {D : PD} (T : EnhancedState D) (C : D.Circle T.state)
    (hC : T.label C = false) :
    (⟨T.state, Function.update T.label C true⟩ : EnhancedState D).qDegree = T.qDegree - 2 := by
  have e1 : (Finset.univ.filter fun C' => T.label C' = false) =
      insert C (Finset.univ.filter fun C' => Function.update T.label C true C' = false) := by
    ext C'
    by_cases hCC : C' = C
    · simp [hCC, hC]
    · simp [hCC]
  have e2 : (Finset.univ.filter fun C' => Function.update T.label C true C' = true) =
      insert C (Finset.univ.filter fun C' => T.label C' = true) := by
    ext C'
    by_cases hCC : C' = C
    · simp [hCC]
    · simp [hCC]
  have h3 : T.height = (⟨T.state, Function.update T.label C true⟩ : EnhancedState D).height := rfl
  unfold EnhancedState.qDegree
  rw [e1, h3, e2, Finset.card_insert_of_notMem (by simp [hC]),
    Finset.card_insert_of_notMem (by simp)]
  push_cast
  ring

end Published3.Khovanov
