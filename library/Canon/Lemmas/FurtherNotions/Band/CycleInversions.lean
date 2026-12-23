/-
The number of inversions inside a cycle of a permutation.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Sort

/-!
# Inversions inside a cycle

An inversion of a permutation `σ` of a linearly ordered set is a pair `i < j` with `σ j < σ i`.  The
number of the inversions between the elements of a cycle of length `T` has the parity of `T - 1`:
its parity is the sign of the restriction of `σ` to the cycle.

* `FurtherNotions.sign_eq_neg_one_pow_card_inversions`: the sign of a permutation.
* `FurtherNotions.even_card_inversions_cycle`: the number of inversions inside a cycle.
-/

open Finset Function Equiv

namespace FurtherNotions

/-- The parity of the number of inversions of a permutation of a finite linearly ordered set is its
sign. -/
theorem sign_eq_neg_one_pow_card_inversions {α : Type*} [Fintype α] [LinearOrder α] (τ : Perm α) :
    Perm.sign τ = (-1) ^ (univ.filter fun p : α × α => p.1 < p.2 ∧ τ p.2 < τ p.1).card := by
  have key : ∀ {n : ℕ} (ρ : Perm (Fin n)), Perm.sign ρ =
      (-1) ^ (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ ρ p.2 < ρ p.1).card := by
    intro n ρ
    rw [Perm.sign_eq_prod_prod_Ioi, ← prod_const, prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [← filter_lt_eq_Ioi, prod_filter]
    refine prod_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rcases lt_or_gt_of_ne (ρ.injective.ne hij.ne) with h | h <;> simp [hij, h, h.not_gt]
    · simp [hij]
  let e : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  rw [← Perm.sign_permCongr e.symm.toEquiv τ, key]
  congr 1
  refine card_bij (fun p _ => (e p.1, e p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_) fun p hp => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_univ _, e.lt_iff_lt.2 h1, e.symm.lt_iff_lt.1 h2⟩
  · rw [Prod.ext_iff] at h
    exact Prod.ext (e.injective h.1) (e.injective h.2)
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    refine ⟨(e.symm p.1, e.symm p.2), mem_filter.2 ⟨mem_univ _, e.symm.lt_iff_lt.2 h1, ?_⟩, ?_⟩
    · change e.symm (τ (e (e.symm p.2))) < e.symm (τ (e (e.symm p.1)))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact e.symm.lt_iff_lt.2 h2
    · simp

/-- A permutation is a cycle on each of its cycles. -/
theorem isCycleOn_setOf_sameCycle {α : Type*} (σ : Perm α) (a : α) :
    σ.IsCycleOn {b | σ.SameCycle a b} :=
  ⟨⟨fun _ hb => Perm.sameCycle_apply_right.2 hb, σ.injective.injOn, fun b hb =>
    ⟨σ.symm b, Perm.sameCycle_symm_apply_right.2 hb, σ.apply_symm_apply b⟩⟩,
    fun _ hb _ hc => hb.symm.trans hc⟩

open Classical in
/-- The number of elements of the cycle of `a` is the least period of `a`. -/
theorem card_sameCycle {α : Type*} [Fintype α] (σ : Perm α) (a : α) :
    (univ.filter fun b => σ.SameCycle a b).card = minimalPeriod σ a := by
  have hs : σ.IsCycleOn ((univ.filter fun b => σ.SameCycle a b : Finset α) : Set α) := by
    simpa using isCycleOn_setOf_sameCycle σ a
  have ha : a ∈ univ.filter fun b => σ.SameCycle a b := by simp [Perm.SameCycle.refl]
  exact Nat.dvd_antisymm
    ((hs.pow_apply_eq ha).1 (by
      rw [← Perm.iterate_eq_pow]
      exact iterate_minimalPeriod))
    (IsPeriodicPt.minimalPeriod_dvd (by
      rw [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow]
      exact (hs.pow_apply_eq ha).2 dvd_rfl))

open Classical in
/-- **Inversions inside a cycle.**  The number of the inversions of `σ` between elements of a cycle
of length `T` has the parity of `T - 1`. -/
theorem even_card_inversions_cycle {α : Type*} [Fintype α] [LinearOrder α] (σ : Perm α) (a : α) :
    Even ((univ.filter fun p : α × α => σ.SameCycle a p.1 ∧ σ.SameCycle a p.2 ∧ p.1 < p.2 ∧
      σ p.2 < σ p.1).card + minimalPeriod σ a + 1) := by
  set s : Finset α := univ.filter fun b => σ.SameCycle a b
  have hmem : ∀ b, b ∈ s ↔ σ.SameCycle a b := fun b => by simp [s]
  have ha : a ∈ s := (hmem a).2 (Perm.SameCycle.refl σ a)
  have hs : σ.IsCycleOn (s : Set α) := by
    simpa [s] using isCycleOn_setOf_sameCycle σ a
  have hcard : s.card = minimalPeriod σ a := by convert! card_sameCycle σ a
  -- the sign of the restriction
  let τ : Perm s := σ.subtypePerm fun _ => hs.apply_mem_iff
  have hsign : Perm.sign τ = (-1) ^ (s.card + 1) := by
    rcases (s : Set α).subsingleton_or_nontrivial with h | h
    · have h1 : s.card = 1 := card_eq_one.2 ⟨a, eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb =>
        h hb ha⟩⟩
      have h2 : Subsingleton s := ⟨fun b c => Subtype.ext (h b.2 c.2)⟩
      rw [h1, Subsingleton.elim τ 1]
      simp
    · have h1 : τ.IsCycle := hs.isCycle_subtypePerm h
      have h2 : τ.support = univ := eq_univ_iff_forall.2 fun b => Perm.mem_support.2 fun h3 =>
        hs.apply_ne h b.2 (congrArg Subtype.val h3)
      rw [h1.sign, h2, card_univ, Fintype.card_coe, pow_succ, mul_neg_one]
  have hpow : (-1 : ℤˣ) ^ (univ.filter fun p : s × s => p.1 < p.2 ∧ τ p.2 < τ p.1).card =
      (-1) ^ (s.card + 1) := by
    rw [← hsign]
    convert! (sign_eq_neg_one_pow_card_inversions τ).symm
  have hN : (univ.filter fun p : s × s => p.1 < p.2 ∧ τ p.2 < τ p.1).card =
      (univ.filter fun p : α × α => σ.SameCycle a p.1 ∧ σ.SameCycle a p.2 ∧ p.1 < p.2 ∧
        σ p.2 < σ p.1).card := by
    refine card_bij (fun p _ => (p.1.1, p.2.1)) (fun p hp => ?_) (fun p _ q _ h => ?_)
      fun p hp => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_univ _, (hmem _).1 p.1.2, (hmem _).1 p.2.2, h1, h2⟩
    · rw [Prod.ext_iff] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hp
      exact ⟨(⟨p.1, (hmem _).2 h1⟩, ⟨p.2, (hmem _).2 h2⟩), mem_filter.2 ⟨mem_univ _, h3, h4⟩, rfl⟩
  rw [← hN, ← hcard, add_assoc, ← neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide), pow_add, hpow,
    ← pow_add, ← two_mul, pow_mul]
  simp

end FurtherNotions
