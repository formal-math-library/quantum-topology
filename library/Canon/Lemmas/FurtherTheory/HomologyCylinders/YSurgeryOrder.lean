/-
A Y-surgery on the product of infinite order modulo surgeries along claspers with two nodes.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DetectedSurgery
import Canon.Lemmas.FurtherTheory.HomologyCylinders.InfiniteOrder

/-!
# The second step of the `Y`-filtration is strict

In genus three and more a surgery on the product along a Y-clasper with independent leaves gives a
homology cylinder which is `Y_1`-equivalent to the product, while none of its powers is
`Y_k`-equivalent to the product for any `k ≥ 2`: a representation in the integral Heisenberg group
tells them apart.

## Main results

* `FurtherTheory.HomologyCylinders.exists_isYGraphSurgery_forall_pow_not_yEquivalent`,
  `FurtherTheory.HomologyCylinders.exists_yEquivalent_one_forall_pow_not_yEquivalent`: the result
  has infinite order.
-/

open FiniteTypeFoundations CylinderLie
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g : ℕ}

/-- **A surgery of infinite order**: no power of the result of some surgery on the product along a
Y-graph is `Y_k`-equivalent to the product, for any `k ≥ 2`. -/
theorem exists_isYGraphSurgery_forall_pow_not_yEquivalent (hg : 3 ≤ g) :
    ∃ (N : Cobordism g g) (hN : N.IsHomologyCylinder), (Cobordism.identity g).IsYGraphSurgery N ∧
      ∀ n : ℕ, n ≠ 0 → ∀ k, 2 ≤ k → ¬ YEquivalent k (Cylinder.mk N hN ^ n) 1 := by
  obtain ⟨N, hcyl, θ, hN, hθ, hθ'⟩ := exists_ySurgery_not_extendsTo hg
  refine ⟨N, hcyl, hN, fun n hn k hk h => ?_⟩
  obtain ⟨K, hK, -⟩ := (Cylinder.mk N hcyl ^ n).2
  exact hθ' n hn K hK
    ((extendsTo_iff_of_yEquivalent (by omega) hk commutator_commutator_heisenberg h hK rfl θ).2 hθ)

/-- **The second step of the `Y`-filtration is strict** in genus three and more: some homology
cylinder is `Y_1`-equivalent to the product and has infinite order modulo `Y_k`-equivalence for
every `k ≥ 2`. -/
theorem exists_yEquivalent_one_forall_pow_not_yEquivalent (hg : 3 ≤ g) :
    ∃ c : Cylinder g, YEquivalent 1 c 1 ∧
      ∀ n : ℕ, n ≠ 0 → ∀ k, 2 ≤ k → ¬ YEquivalent k (c ^ n) 1 := by
  obtain ⟨N, hcyl, hN, h⟩ := exists_isYGraphSurgery_forall_pow_not_yEquivalent hg
  exact ⟨Cylinder.mk N hcyl, .symm _ _ (.rel _ _ ⟨_, _, rfl, rfl,
    Cobordism.IsYGraphSurgery.isYkSurgery_one hN⟩), h⟩

end FurtherTheory.HomologyCylinders

end
