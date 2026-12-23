/-
The elements below the top of a balanced interval and the official interval of the absolute order.
-/
import Canon.Lemmas.GarsideBaxter.Garside.GluedAspherical

/-!
# Balanced intervals and the absolute order

A `GarsideBaxter.BalancedInterval` has any subadditive length.  For the reflection length of a
Coxeter group it consists of the elements of the official interval `[1, w]` of the absolute order,
and every official interval is balanced.

## Main results

* `Published2.Links.BalancedInterval.belowSet_eq`
* `Published2.Links.BalancedInterval.exists_belowSet_eq`
-/

namespace Published2.Links.BalancedInterval

open GarsideBaxter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **A balanced interval for the reflection length is the official interval** `[1, w]` of the
absolute order, with the same top `w`. -/
theorem belowSet_eq (I : GarsideBaxter.BalancedInterval W) (h : I.len = reflectionLength cs) :
    I.belowSet = reflectionInterval cs I.delta := by
  rw [GarsideBaxter.BalancedInterval.belowSet, reflectionInterval, h]

/-- **Every official interval is balanced:** it is the set of elements of a balanced interval for
the reflection length. -/
theorem exists_belowSet_eq (w : W) : ∃ I : GarsideBaxter.BalancedInterval W,
    I.len = reflectionLength cs ∧ I.delta = w ∧ I.belowSet = reflectionInterval cs w :=
  ⟨coxeterBalanced cs w, rfl, rfl, rfl⟩

end Published2.Links.BalancedInterval
