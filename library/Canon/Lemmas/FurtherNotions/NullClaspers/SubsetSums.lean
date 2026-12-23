/-
Alternating sums over unions of sets.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Alternating sums over unions of sets

Let `g` be a function of the finite subsets of a type, with values in a commutative group, such that
its alternating sums over the cubes `J ∪ {a i | i ∈ I}`, for `I ⊆ {1, …, n}`, vanish.  Then so do
its alternating sums over the cubes `J ∪ ⋃_{i ∈ I} A i`, for disjoint non-empty finite sets `A i`.

## Main results

* `FurtherNotions.NullClaspers.sum_biUnion_eq_zero`: the statement.
-/

namespace FurtherNotions.NullClaspers

variable {α V : Type*} [DecidableEq α] [AddCommGroup V] {n : ℕ}

/-- A sum over all sets splits in two, by an element. -/
theorem sum_finset_eq_add_insert (i : Fin n) (F : Finset (Fin n) → V) :
    ∑ I, F I = ∑ I ∈ (Finset.univ.erase i).powerset, (F I + F (insert i I)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_powerset_insert (Finset.notMem_erase i _),
    Finset.insert_erase (Finset.mem_univ i), Finset.powerset_univ]

/-- An alternating sum over a cube is the sum of two such sums when one of the sets is split. -/
theorem sum_biUnion_update (g : Finset α → V) (A : Fin n → Finset α) (J : Finset α) {i : Fin n}
    {a : α} (ha : a ∈ A i) :
    ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • g (J ∪ I.biUnion A) =
      ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • g (J ∪ I.biUnion (Function.update A i {a})) +
        ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card •
          g (insert a J ∪ I.biUnion (Function.update A i ((A i).erase a))) := by
  rw [sum_finset_eq_add_insert i, sum_finset_eq_add_insert i, sum_finset_eq_add_insert i,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hi : i ∉ I := fun h => Finset.notMem_erase i _ (Finset.mem_powerset.1 hI h)
  have hu : ∀ B : Finset α, I.biUnion (Function.update A i B) = I.biUnion A := fun B =>
    Finset.biUnion_congr rfl fun j hj =>
    Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  have h1 : J ∪ ({a} ∪ I.biUnion A) = insert a J ∪ I.biUnion A := by
    ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have h2 : insert a J ∪ ((A i).erase a ∪ I.biUnion A) = J ∪ (A i ∪ I.biUnion A) := by
    ext x
    by_cases hx : x = a
    · subst hx
      simp [ha]
    · simp [hx]
  simp only [Finset.card_insert_of_notMem hi, Finset.biUnion_insert, Function.update_self, hu, h1,
    h2, pow_succ]
  simp only [mul_neg, mul_one, neg_zsmul]
  abel

/-- **Alternating sums over unions of sets.** -/
theorem sum_biUnion_eq_zero {g : Finset α → V}
    (h : ∀ (J : Finset α) (a : Fin n → α), Function.Injective a → (∀ i, a i ∉ J) →
      ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • g (J ∪ I.image a) = 0)
    {A : Fin n → Finset α} (hA : ∀ i, (A i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) {J : Finset α} (hJ : ∀ i, Disjoint J (A i)) :
    ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • g (J ∪ I.biUnion A) = 0 := by
  induction hk : ∑ i, (A i).card using Nat.strong_induction_on generalizing A J with
  | _ k ih =>
    by_cases h1 : ∀ i, (A i).card = 1
    · choose a ha using fun i => Finset.card_eq_one.1 (h1 i)
      obtain rfl : A = fun i => {a i} := funext ha
      refine Eq.trans ?_ (h J a (fun i j e => by_contra fun hij => ?_) fun i =>
        Finset.disjoint_singleton_right.1 (hJ i))
      · simp only [Finset.biUnion_singleton]
      · exact Finset.disjoint_singleton.1 (hd hij) e
    · obtain ⟨i, hi⟩ := not_forall.1 h1
      have h2 : 1 < (A i).card := lt_of_le_of_ne (Finset.card_pos.2 (hA i)) (Ne.symm hi)
      obtain ⟨a, ha⟩ := hA i
      have hlt : ∀ B : Finset α, B.card < (A i).card →
          ∑ j, (Function.update A i B j).card < k := fun B hB => by
        rw [← hk]
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by simpa using hB⟩
        by_cases hj : j = i
        · subst hj
          simpa using hB.le
        · rw [Function.update_of_ne hj]
      have hupd : ∀ B : Finset α, B ⊆ A i → ∀ j, Function.update A i B j ⊆ A j := fun B hB j => by
        by_cases hj : j = i
        · subst hj
          simpa using hB
        · rw [Function.update_of_ne hj]
      have hne : ∀ B : Finset α, B.Nonempty → ∀ j, (Function.update A i B j).Nonempty :=
        fun B hB j => by
          by_cases hj : j = i
          · subst hj
            simpa using hB
          · rw [Function.update_of_ne hj]
            exact hA j
      have hs : ({a} : Finset α) ⊆ A i := Finset.singleton_subset_iff.2 ha
      rw [sum_biUnion_update g A J ha,
        ih _ (hlt {a} (by simpa using h2)) (hne _ (Finset.singleton_nonempty a))
          (fun j l hjl => (hd hjl).mono (hupd _ hs j) (hupd _ hs l))
          (fun j => (hJ j).mono_right (hupd _ hs j)) rfl,
        ih _ (hlt _ (Finset.card_erase_lt_of_mem ha)) (hne _ ?_)
          (fun j l hjl => (hd hjl).mono (hupd _ (Finset.erase_subset _ _) j)
            (hupd _ (Finset.erase_subset _ _) l)) (fun j => ?_) rfl, add_zero]
      · rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
        omega
      · rw [Finset.disjoint_insert_left]
        refine ⟨fun h3 => ?_, (hJ j).mono_right (hupd _ (Finset.erase_subset _ _) j)⟩
        by_cases hj : j = i
        · subst hj
          simp at h3
        · rw [Function.update_of_ne hj] at h3
          exact Finset.disjoint_left.1 (hd hj) h3 ha

end FurtherNotions.NullClaspers
