/-
Sums over the cosets of the trivial subgroup.
-/
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Sums over the cosets of the trivial subgroup
-/

namespace Published2.Automorphy

/-- A sum over the cosets of the trivial subgroup is a sum over the group. -/
theorem tsum_out_rightRel_bot {G : Type*} [Group G] {V : Type*} [AddCommMonoid V]
    [TopologicalSpace V] (F : G → V) :
    ∑' q : Quotient (QuotientGroup.rightRel (⊥ : Subgroup G)), F q.out = ∑' g, F g := by
  have h1 : Function.Surjective
      (Quotient.out : Quotient (QuotientGroup.rightRel (⊥ : Subgroup G)) → G) := fun g => by
    have h2 := QuotientGroup.rightRel_apply.1
      (Quotient.mk_out (s := QuotientGroup.rightRel (⊥ : Subgroup G)) g)
    exact ⟨_, (mul_inv_eq_one.1 (Subgroup.mem_bot.1 h2)).symm⟩
  exact (Equiv.ofBijective _ ⟨Quotient.out_injective, h1⟩).tsum_eq F

end Published2.Automorphy
