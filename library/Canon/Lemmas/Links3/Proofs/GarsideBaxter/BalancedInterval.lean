/-
The balanced interval below an element of a Coxeter group.
-/
import Canon.Lemmas.GarsideBaxter.Garside.GluedAspherical

/-!
# The interval below an element of a Coxeter group

The proofs about the groups of intervals use a length on a group together with the top of an
interval. For the reflection length of a Coxeter group this is the interval `[1, w]`.

## Main results

* `Published3.Links.BalancedInterval.belowSet_coxeterBalanced`
-/

open GarsideBaxter

namespace Published3.Links.BalancedInterval

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)

/-- **The balanced interval of an element is the interval `[1, w]`** of the reflection length. -/
theorem belowSet_coxeterBalanced :
    (coxeterBalanced cs w).belowSet = reflectionInterval cs w ∧
      (coxeterBalanced cs w).len = reflectionLength cs ∧ (coxeterBalanced cs w).delta = w :=
  ⟨rfl, rfl, rfl⟩

end Published3.Links.BalancedInterval
