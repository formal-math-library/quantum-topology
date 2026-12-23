/-
Pure elements of the algebra of the complementary states are official pure elements.
-/
import Canon.Lemmas.BorderedKnot.Duality.KoszulComplex

/-!
# Pure elements of the algebra of the complementary states

The states complementary to those of a slice with `m` points, with `k` intervals and the upward
points `S` are the states with `m + 1 - k` intervals, and the points outside `S` point upward.  The
pure elements `BorderedKnot.Duality.DualElement m k S` of their algebra are the official pure
elements for these numbers.

## Main results

* `Published2.Links.BorderedKnot.dualElement_eq`
* `Published2.Links.BorderedKnot.pureElement_eq`
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot

/-- **The pure elements of the algebra of the complementary states are official pure elements**, for
the complementary number of intervals and the complementary set of upward points. -/
theorem dualElement_eq (m k : ℕ) (S : Finset ℕ) :
    Duality.DualElement m k S = PureElement m (m + 1 - k) (Finset.Icc 1 m \ S) :=
  rfl

/-- **All official pure elements are of this kind:** those of a slice are the pure elements of the
algebra of the states complementary to the complementary ones. -/
theorem pureElement_eq {m k : ℕ} {S : Finset ℕ} (hk : k ≤ m + 1) (hS : S ⊆ Finset.Icc 1 m) :
    PureElement m k S = Duality.DualElement m (m + 1 - k) (Finset.Icc 1 m \ S) := by
  rw [dualElement_eq, Nat.sub_sub_self hk, Finset.sdiff_sdiff_eq_self hS]

end Published2.Links.BorderedKnot
