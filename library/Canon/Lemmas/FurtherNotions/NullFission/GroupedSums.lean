/-
Alternating sums over unions of disjoint sets, in a decreasing filtration.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.Abel

/-!
# Alternating sums over unions of sets, in a filtration

Let `v` be a function of the finite subsets of a type, and let its alternating sum over the subsets
of every set `S` lie in the step `#S` of a decreasing filtration.  Then the alternating sum over the
unions of the members of a family of `n` disjoint sets lies in the step `n`.

## Main results

* `FurtherNotions.NullFission.sum_biUnion_mem`: the statement.
-/

namespace FurtherNotions.NullFission

variable {R V α ι : Type*} [Ring R] [AddCommGroup V] [Module R V] [DecidableEq α] [DecidableEq ι]
  {E : ℕ → Submodule R V}

/-- An alternating sum over the subsets of a set with one more element `a` is the difference of two
sums, without and with `a`. -/
theorem sum_powerset_insert_neg_one_pow (g : Finset α → V) {a : α} {S : Finset α} (ha : a ∉ S) :
    ∑ I ∈ (insert a S).powerset, (-1 : R) ^ I.card • g I =
      ∑ I ∈ S.powerset, (-1 : R) ^ I.card • (g I - g (insert a I)) := by
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.1 hI h), pow_succ, mul_neg,
    mul_one, neg_smul, smul_sub, sub_eq_add_neg]

/-- The alternating sums over the sets between `J` and `J ∪ S` lie in the step `#S` of the
filtration when those over the subsets of every set do. -/
theorem sum_union_mem (hE : Antitone E) {v : Finset α → V}
    (hv : ∀ S : Finset α, ∑ I ∈ S.powerset, (-1 : R) ^ I.card • v I ∈ E S.card) (J S : Finset α) :
    ∑ I ∈ S.powerset, (-1 : R) ^ I.card • v (I ∪ J) ∈ E S.card := by
  induction J using Finset.induction_on generalizing S with
  | empty => simpa using hv S
  | insert b J _ ih =>
    by_cases hb : b ∈ S
    · rw [← Finset.insert_erase hb, sum_powerset_insert_neg_one_pow (fun I => v (I ∪ insert b J))
        (Finset.notMem_erase b S), Finset.sum_eq_zero fun I _ => ?_]
      · exact zero_mem _
      · rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem, sub_self, smul_zero]
    · have h := sum_powerset_insert_neg_one_pow (R := R) (fun I => v (I ∪ J)) hb
      simp only [smul_sub, Finset.sum_sub_distrib] at h
      have h' : ∑ I ∈ S.powerset, (-1 : R) ^ I.card • v (I ∪ insert b J) =
          ∑ I ∈ S.powerset, (-1 : R) ^ I.card • v (I ∪ J) -
            ∑ I ∈ (insert b S).powerset, (-1 : R) ^ I.card • v (I ∪ J) := by
        rw [h, sub_sub_cancel]
        simp only [Finset.union_insert, Finset.insert_union]
      rw [h']
      exact sub_mem (ih S) (hE (Finset.card_le_card (Finset.subset_insert b S)) (ih _))

/-- Adding a set `B`, disjoint from those over which the sums are taken, raises the step by one. -/
theorem sum_sub_union_mem {g : Finset α → V} {T : Finset α} {c : ℕ}
    (hg : ∀ J S, Disjoint S T → ∑ I ∈ S.powerset, (-1 : R) ^ I.card • g (I ∪ J) ∈ E (c + S.card))
    {B : Finset α} (hB : Disjoint B T) (J S : Finset α) (hS : Disjoint S (B ∪ T)) :
    ∑ I ∈ S.powerset, (-1 : R) ^ I.card • (g (I ∪ J) - g (I ∪ J ∪ B)) ∈ E (c + 1 + S.card) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B _ ih =>
    have ha : a ∉ S := fun h => Finset.disjoint_left.1 hS h (by simp)
    have h₁ := ih (hB.mono_left (Finset.subset_insert a B))
      (hS.mono_right (Finset.union_subset_union_left (Finset.subset_insert a B)))
    have h₂ := hg (J ∪ B) (insert a S) (Finset.disjoint_insert_left.2
      ⟨Finset.disjoint_left.1 hB (Finset.mem_insert_self a B),
        hS.mono_right Finset.subset_union_right⟩)
    rw [sum_powerset_insert_neg_one_pow (fun I => g (I ∪ (J ∪ B))) ha,
      Finset.card_insert_of_notMem ha, add_comm S.card, ← add_assoc] at h₂
    convert add_mem h₁ h₂ using 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← smul_add, ← Finset.union_assoc, Finset.insert_union, ← Finset.union_assoc,
      Finset.union_insert, sub_add_sub_cancel]

/-- **Alternating sums over unions of sets, in a filtration.** -/
theorem sum_biUnion_mem (hE : Antitone E) {v : Finset α → V}
    (hv : ∀ S : Finset α, ∑ I ∈ S.powerset, (-1 : R) ^ I.card • v I ∈ E S.card) {A : ι → Finset α}
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (X : Finset ι) :
    ∑ I ∈ X.powerset, (-1 : R) ^ I.card • v (I.biUnion A) ∈ E X.card := by
  suffices h : ∀ J S, Disjoint S (X.biUnion A) → ∑ I ∈ S.powerset, (-1 : R) ^ I.card •
      ∑ I' ∈ X.powerset, (-1 : R) ^ I'.card • v (I ∪ J ∪ I'.biUnion A) ∈ E (X.card + S.card) by
    simpa using h ∅ ∅ (Finset.disjoint_empty_left _)
  induction X using Finset.induction_on with
  | empty => simpa using fun J S => sum_union_mem hE hv J S
  | insert i X hi ih =>
    intro J S hS
    have h := sum_sub_union_mem (g := fun J => ∑ I' ∈ X.powerset, (-1 : R) ^ I'.card •
      v (J ∪ I'.biUnion A)) ih (B := A i) ((Finset.disjoint_biUnion_right _ _ _).2 fun j hj =>
        hA fun h => hi (h ▸ hj)) J S (by rwa [← Finset.biUnion_insert])
    rw [Finset.card_insert_of_notMem hi]
    convert h using 1
    refine Finset.sum_congr rfl fun I _ => congrArg _ ?_
    rw [sum_powerset_insert_neg_one_pow (fun I' => v (I ∪ J ∪ I'.biUnion A)) hi,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [smul_sub, Finset.biUnion_insert, ← Finset.union_assoc]

end FurtherNotions.NullFission
