/-
Maps with one input on the exterior algebra in one generator.
-/
import Canon.Lemmas.FurtherTheory.BorderedKnot.ExteriorModules
import Canon.Lemmas.FurtherTheory.BorderedKnot.OneInputMaps

/-!
# Maps with one input on the exterior algebra

The values of maps with one input on the unit and the generator of the exterior algebra, which is
the slice algebra of one upward point with both intervals free.

## Main results

* `FurtherTheory.ExteriorModules.sum_returning_letter`: the products of two such maps.
* `FurtherTheory.ExteriorModules.counted_letter`: the number of generators.
-/

namespace FurtherTheory.ExteriorModules

open BorderedKnot SliceAlgebra

/-- The value on a letter. -/
theorem returning_letter (g : PureElement 1 0 {1} → SliceAlgebra 1 0 {1}) (b : Bool) :
    returning g state [letter b] state = g (letter b) := by
  rw [returning]
  exact if_pos ⟨eq_state _, eq_state _⟩

/-- The product of the values on two letters. -/
theorem sum_returning_letter (g h : PureElement 1 0 {1} → SliceAlgebra 1 0 {1}) (b b' : Bool) :
    ∑ z : IdemState 1 0, returning g state [letter b] z * returning h z [letter b'] state =
      g (letter b) * h (letter b') :=
  (sum_returning g h state state (letter b) (letter b')).trans
    (if_pos ⟨eq_state _, eq_state _, eq_state _⟩)

/-- The unit has no generator and the generator one. -/
theorem counted_letter (b : Bool) :
    counted (letter b) = if b then basisElem (letter true) else 0 := by
  cases b
  · exact zero_nsmul _
  · exact one_nsmul _

/-- The generator is not zero. -/
theorem letter_ne_zero (b : Bool) : (basisElem (letter b) : SliceAlgebra 1 0 {1}) ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

end FurtherTheory.ExteriorModules
