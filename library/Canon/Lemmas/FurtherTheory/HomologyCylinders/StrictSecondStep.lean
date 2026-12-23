/-
A surgery along a Y-graph that no surgeries along claspers with more nodes replace.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DetectedSurgery

/-!
# A Y-surgery that is no `Y_k`-equivalence for `k ≥ 2`

In genus three and more a surgery on the product along a Y-graph with independent leaves gives a
cobordism that is `Y_k`-equivalent to the product for no `k ≥ 2`: surgeries along *connected*
claspers with several nodes keep the flat Heisenberg bundles over the boundary that extend, and
this surgery does not.  A Y-graph with a second, trivial Y-graph beside it has two nodes and the
same result, so the connectedness of the clasper matters.

## Main result

* `FurtherTheory.HomologyCylinders.exists_isYGraphSurgery_not_ykEquivalent`.
-/

open FiniteTypeFoundations

noncomputable section

namespace FurtherTheory.HomologyCylinders

/-- **A Y-surgery that leaves the `Y_k`-class** for all `k ≥ 2`: in genus three and more some
surgery on the product along a Y-graph gives a cobordism that is not `Y_k`-equivalent to it. -/
theorem exists_isYGraphSurgery_not_ykEquivalent {g : ℕ} (hg : 3 ≤ g) :
    ∃ N : Cobordism g g, (Cobordism.identity g).IsYGraphSurgery N ∧ ∀ k, 2 ≤ k →
      ¬ YkEquivalent k (Quot.mk _ (Cobordism.identity g) : CobordismClass g g) (Quot.mk _ N) := by
  obtain ⟨N, θ, hN, h, h'⟩ := exists_isYGraphSurgery_not_extendsTo hg
  exact ⟨N, hN, fun k hk e => h' ((e.extendsTo_iff (by omega) hk commutator_commutator_heisenberg
    (Cobordism.firstHomologyMap_identity_ends g) θ).1 h)⟩

end FurtherTheory.HomologyCylinders

end
