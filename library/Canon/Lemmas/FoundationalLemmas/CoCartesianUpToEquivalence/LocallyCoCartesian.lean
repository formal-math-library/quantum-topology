import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Hom.Basic

/-!
# The subsets of a two-element set over the chain `0 < 1 < 2`

The square of the subsets of a two-element set maps to `0 < 1 < 2` by sending the empty set to
`0`, `{true}` to `1`, and the subsets containing `false` to `2`. Above every element there is a
least one over each larger point of the chain, so that the map of nerves has locally coCartesian
lifts; but the least one over `1` is not below all those over `2`.
-/

namespace FoundationalLemmas

/-- The map of the square to the chain. -/
def squareOverChain : Finset Bool →o Fin 3 where
  toFun q := if false ∈ q then 2 else if true ∈ q then 1 else 0
  monotone' := by decide

/-- Above every element there is a least one over every larger point of the chain. -/
theorem exists_least_in_fibre_squareOverChain :
    ∀ x p, squareOverChain x ≤ p → ∃ y, x ≤ y ∧ squareOverChain y = p ∧
      ∀ z, x ≤ z → squareOverChain z = p → y ≤ z := by
  decide

/-- The least element over `1` is not below all larger elements over larger points. -/
theorem not_exists_least_above_squareOverChain :
    ¬ ∃ y, (∅ : Finset Bool) ≤ y ∧ squareOverChain y = 1 ∧
      ∀ z, (∅ : Finset Bool) ≤ z → 1 ≤ squareOverChain z → y ≤ z := by
  decide

end FoundationalLemmas
