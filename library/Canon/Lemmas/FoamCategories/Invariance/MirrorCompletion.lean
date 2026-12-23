/-
The shift of a reversed sequence of divided powers.
-/
import Canon.Lemmas.FoamCategories.Invariance.GradedMirror
import Canon.Lemmas.FoamCategories.Invariance.MirrorDivided
import Canon.Lemmas.FoamCategories.Invariance.DivPowOperator

/-!
# The shift of a reversed sequence

* `FoamCat.divShift_reverse`: reversing a sequence of divided powers keeps its shift.
-/

universe u

open KacMoody

namespace FoamCat

variable {I : Type u} (C : QuantumGroup.CartanDatum I)

/-- The reversed sequence has the same shift. -/
theorem divShift_reverse (w : List (ℤˣ × I × ℕ)) : divShift C w.reverse = divShift C w := by
  rw [divShift, divShift, List.map_reverse, List.sum_reverse]

end FoamCat
