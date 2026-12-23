/-
The order of the stated arcs in the canonical basis of the bigon.
-/
import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis

/-!
# The order of stated arcs of the bigon

The canonical basis of the stated skein algebra of the bigon consists of products of arcs whose
states decrease on one edge and increase on the other one.  The order of the arcs that the proofs
use for this is the product order, with the states on the right edge in the opposite order.

## Main results

* `Published2.Links.SortedPair.isSortedPair_iff`
-/

open OrderDual Canon.Skein.BigonSkeinAlgebra

namespace Published2.Links.SortedPair

/-- **The order of arcs.**  The order of the proofs on the pairs of states of an arc is the product
order of Mathlib on `ℤˣ × ℤˣᵒᵈ`. -/
theorem isSortedPair_iff (p q : ℤˣ × ℤˣ) :
    IsSortedPair p q ↔ Prod.map id toDual p ≤ Prod.map id toDual q :=
  Iff.rfl

end Published2.Links.SortedPair
