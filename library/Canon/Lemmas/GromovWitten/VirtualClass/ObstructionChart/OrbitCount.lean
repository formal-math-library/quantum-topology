import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.Index

/-!
# The orders of the stabilisers of an orbit

## Main results

* `GromovWitten.finsum_card_stabilizer`: their sum is the order of the group.
-/

namespace GromovWitten

open MulAction

/-- The orders of the stabilisers of the points of an orbit add up to the order of the group. -/
theorem finsum_card_stabilizer {G X : Type*} [Group G] [Finite G] [MulAction G X] (x : X) :
    ∑ᶠ y ∈ orbit G x, (Nat.card (stabilizer G y) : ℚ) = Nat.card G := by
  have h : ∀ y ∈ orbit G x, (Nat.card (stabilizer G y) : ℚ) = Nat.card (stabilizer G x) :=
    fun y hy => congrArg _ (Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel hy).toEquiv)
  have hf : (orbit G x).Finite := Set.finite_range _
  rw [finsum_mem_congr rfl h, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ hf, ← index_stabilizer, nsmul_eq_mul, ← Nat.cast_mul,
    Subgroup.index_mul_card]

end GromovWitten
