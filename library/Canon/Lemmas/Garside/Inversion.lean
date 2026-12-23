/-
Inversions of permutations of `Fin n`, adjacent transpositions and reduced words.
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring

/-!
# Inversions of permutations and reduced words

The number of inversions of a permutation of `Fin n` is its length as a product of adjacent
transpositions. This file sets up that length function and the reduced words of a permutation,
as needed for the permutation braids of Garside's theory.

* `Garside.Perm.invCount`: the number of inversions of a permutation.
* `Garside.Perm.adjSwap`: the adjacent transposition of `i` and `i + 1` in `Fin (m + 1)`.
* `Garside.Perm.invCount_mul_adjSwap_of_lt`, `Garside.Perm.invCount_mul_adjSwap_of_gt`: multiplying
  by an adjacent transposition changes the number of inversions by one, up or down according to
  the order of the two values exchanged.
* `Garside.Perm.wordPerm`, `Garside.Perm.IsReduced`: the permutation of a word in the generators,
  and reduced words.
* `Garside.Perm.exists_isReduced`: every permutation has a reduced word.
* `Garside.Perm.invCount_mul_le`: the length is subadditive.
-/

open Equiv

namespace Garside.Perm

variable {n m : ℕ}

/-- The set of inversions of a permutation `v` of `Fin n`: the pairs `a < b` with `v b < v a`. -/
def inversions (v : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ v p.2 < v p.1

/-- The number of inversions of a permutation of `Fin n`, its Coxeter length. -/
def invCount (v : Equiv.Perm (Fin n)) : ℕ := (inversions v).card

/-- Membership in the set of inversions. -/
theorem mem_inversions {v : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ inversions v ↔ p.1 < p.2 ∧ v p.2 < v p.1 := by
  simp [inversions]

/-- The identity has no inversion. -/
@[simp] theorem invCount_one : invCount (1 : Equiv.Perm (Fin n)) = 0 := by
  simp only [invCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro p hp
  rw [mem_inversions] at hp
  simp only [Equiv.Perm.coe_one, id_eq] at hp
  exact lt_asymm hp.1 hp.2

/-- The adjacent transposition exchanging `i` and `i + 1`. -/
def adjSwap (i : Fin m) : Equiv.Perm (Fin (m + 1)) := swap i.castSucc i.succ

/-- An adjacent transposition is an involution. -/
@[simp] theorem adjSwap_mul_self (i : Fin m) : adjSwap i * adjSwap i = 1 := by
  simp [adjSwap]

/-- An adjacent transposition is its own inverse. -/
@[simp] theorem adjSwap_inv (i : Fin m) : (adjSwap i)⁻¹ = adjSwap i := by
  simp [adjSwap]

/-- The adjacent transposition of `i` and `i + 1` sends `i` to `i + 1`. -/
@[simp] theorem adjSwap_castSucc (i : Fin m) : adjSwap i i.castSucc = i.succ := by
  simp [adjSwap]

/-- The adjacent transposition of `i` and `i + 1` sends `i + 1` to `i`. -/
@[simp] theorem adjSwap_succ (i : Fin m) : adjSwap i i.succ = i.castSucc := by
  simp [adjSwap]

/-- The values of an adjacent transposition. -/
theorem adjSwap_apply (i : Fin m) (a : Fin (m + 1)) :
    adjSwap i a = if a = i.castSucc then i.succ else if a = i.succ then i.castSucc else a := by
  simp [adjSwap, swap_apply_def]

/-- The adjacent transposition of `i` and `i + 1` keeps the order of every pair of points other
than the pair `(i, i + 1)`. -/
theorem adjSwap_lt_adjSwap {i : Fin m} {a b : Fin (m + 1)} (hab : a < b)
    (h : ¬ (a = i.castSucc ∧ b = i.succ)) : adjSwap i a < adjSwap i b := by
  rw [adjSwap_apply, adjSwap_apply]
  simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
  split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ]) <;> omega

/-- Applying an adjacent transposition twice gives back the point. -/
@[simp] theorem adjSwap_adjSwap (i : Fin m) (a : Fin (m + 1)) : adjSwap i (adjSwap i a) = a := by
  simp [adjSwap]

/-- If `v i < v (i + 1)`, then exchanging `i` and `i + 1` before `v` adds one inversion. -/
theorem invCount_mul_adjSwap_of_lt {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v i.castSucc < v i.succ) : invCount (v * adjSwap i) = invCount v + 1 := by
  have hmem : (i.castSucc, i.succ) ∈ inversions (v * adjSwap i) := by
    simp [mem_inversions, h]
  rw [invCount, invCount, ← Finset.card_erase_add_one hmem]
  congr 1
  refine Finset.card_nbij' (fun p => (adjSwap i p.1, adjSwap i p.2))
    (fun p => (adjSwap i p.1, adjSwap i p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_inversions, Equiv.Perm.coe_mul,
      Function.comp_apply, Set.mem_singleton_iff, Prod.mk.injEq] at hp ⊢
    exact ⟨adjSwap_lt_adjSwap hp.1.1 hp.2, hp.1.2⟩
  · rintro ⟨a, b⟩ hp
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_inversions, Equiv.Perm.coe_mul,
      Function.comp_apply, Set.mem_singleton_iff, Prod.mk.injEq, adjSwap_adjSwap] at hp ⊢
    have hne : ¬ (a = i.castSucc ∧ b = i.succ) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm h hp.2
    refine ⟨⟨adjSwap_lt_adjSwap hp.1 hne, hp.2⟩, ?_⟩
    rintro ⟨h1, h2⟩
    have ha : a = i.succ := by rw [← adjSwap_adjSwap i a, h1, adjSwap_castSucc]
    have hb : b = i.castSucc := by rw [← adjSwap_adjSwap i b, h2, adjSwap_succ]
    have h3 := hp.1
    rw [ha, hb, Fin.lt_def] at h3
    simp at h3
  · rintro ⟨a, b⟩ _
    simp
  · rintro ⟨a, b⟩ _
    simp

/-- If `v (i + 1) < v i`, then exchanging `i` and `i + 1` before `v` removes one inversion. -/
theorem invCount_mul_adjSwap_of_gt {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v i.succ < v i.castSucc) : invCount (v * adjSwap i) + 1 = invCount v := by
  have h' : (v * adjSwap i) i.castSucc < (v * adjSwap i) i.succ := by simpa using h
  have := invCount_mul_adjSwap_of_lt h'
  rw [mul_assoc, adjSwap_mul_self, mul_one] at this
  exact this.symm

/-- Multiplying on the right by an adjacent transposition adds at most one inversion. -/
theorem invCount_mul_adjSwap_le (v : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    invCount (v * adjSwap i) ≤ invCount v + 1 := by
  rcases lt_trichotomy (v i.castSucc) (v i.succ) with h | h | h
  · exact (invCount_mul_adjSwap_of_lt h).le
  · simp [Fin.ext_iff] at h
  · have := invCount_mul_adjSwap_of_gt h
    omega

/-- A permutation and its inverse have the same number of inversions. -/
theorem invCount_inv (v : Equiv.Perm (Fin n)) : invCount v⁻¹ = invCount v := by
  refine Finset.card_nbij' (fun p => (v⁻¹ p.2, v⁻¹ p.1)) (fun p => (v p.2, v p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, mem_inversions] at hp ⊢
    simpa using ⟨hp.2, hp.1⟩
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, mem_inversions] at hp ⊢
    simpa using ⟨hp.2, hp.1⟩
  · rintro ⟨a, b⟩ _
    simp
  · rintro ⟨a, b⟩ _
    simp

/-- If `i` comes before `i + 1` in the inverse of `v`, then exchanging the values `i` and `i + 1`
after `v` adds one inversion. -/
theorem invCount_adjSwap_mul_of_lt {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v⁻¹ i.castSucc < v⁻¹ i.succ) : invCount (adjSwap i * v) = invCount v + 1 := by
  rw [← invCount_inv, mul_inv_rev, adjSwap_inv, invCount_mul_adjSwap_of_lt h, invCount_inv]

/-- If `i + 1` comes before `i` in the inverse of `v`, then exchanging the values `i` and `i + 1`
after `v` removes one inversion. -/
theorem invCount_adjSwap_mul_of_gt {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v⁻¹ i.succ < v⁻¹ i.castSucc) : invCount (adjSwap i * v) + 1 = invCount v := by
  rw [← invCount_inv, mul_inv_rev, adjSwap_inv, invCount_mul_adjSwap_of_gt h, invCount_inv]

/-- Multiplying on the left by an adjacent transposition adds at most one inversion. -/
theorem invCount_adjSwap_mul_le (v : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    invCount (adjSwap i * v) ≤ invCount v + 1 := by
  rw [← invCount_inv, mul_inv_rev, adjSwap_inv, ← invCount_inv v]
  exact invCount_mul_adjSwap_le _ _

/-- A permutation of `Fin (m + 1)` without descents is the identity. -/
theorem eq_one_of_forall_lt {v : Equiv.Perm (Fin (m + 1))}
    (h : ∀ i : Fin m, v i.castSucc < v i.succ) : v = 1 := by
  have hv : StrictMono v := Fin.strictMono_iff_lt_succ.2 h
  ext a
  rw [hv.eq_id]
  rfl

/-- A permutation other than the identity has a descent. -/
theorem exists_descent_of_ne_one {v : Equiv.Perm (Fin (m + 1))} (hv : v ≠ 1) :
    ∃ i : Fin m, v i.succ < v i.castSucc := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  refine hv (eq_one_of_forall_lt fun i => lt_of_le_of_ne (hcon i) ?_)
  intro h
  simpa [Fin.ext_iff] using v.injective h

/-- The values of an adjacent transposition, as natural numbers. -/
theorem adjSwap_val (i : Fin m) (a : Fin (m + 1)) :
    ((adjSwap i a : Fin (m + 1)) : ℕ) =
      if (a : ℕ) = i then (i : ℕ) + 1 else if (a : ℕ) = i + 1 then (i : ℕ) else a := by
  rw [adjSwap_apply]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp

/-- Adjacent transpositions of two disjoint pairs commute. -/
theorem adjSwap_comm {i j : Fin m} (h : (i : ℕ) + 2 ≤ j) :
    adjSwap i * adjSwap j = adjSwap j * adjSwap i := by
  ext a
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_val]
  split_ifs <;> omega

/-- Adjacent transpositions of two overlapping pairs satisfy the braid relation. -/
theorem adjSwap_braid {i j : Fin m} (h : (i : ℕ) + 1 = j) :
    adjSwap i * adjSwap j * adjSwap i = adjSwap j * adjSwap i * adjSwap j := by
  have hb : i.succ = j.castSucc := by simp [Fin.ext_iff, h]
  have h1 : i.castSucc ≠ j.castSucc := by simp [Fin.ext_iff]; omega
  have h2 : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
  have h3 : j.succ ≠ j.castSucc := by simp [Fin.ext_iff]
  simp only [adjSwap, hb]
  rw [swap_mul_swap_mul_swap h1 h2, swap_comm i.castSucc j.castSucc, swap_comm j.castSucc j.succ,
    swap_mul_swap_mul_swap h3 h2.symm, swap_comm]

/-- The permutation of a word in the generators: the product of its adjacent transpositions. -/
def wordPerm (w : List (Fin m)) : Equiv.Perm (Fin (m + 1)) := (w.map adjSwap).prod

/-- The empty word has the identity permutation. -/
@[simp] theorem wordPerm_nil : wordPerm ([] : List (Fin m)) = 1 := rfl

/-- The permutation of a word with a first letter. -/
@[simp] theorem wordPerm_cons (i : Fin m) (w : List (Fin m)) :
    wordPerm (i :: w) = adjSwap i * wordPerm w := by
  simp [wordPerm]

/-- The permutation of a concatenation is the product of the permutations. -/
@[simp] theorem wordPerm_append (u v : List (Fin m)) :
    wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm]

/-- The reversed word has the inverse permutation. -/
theorem wordPerm_reverse (w : List (Fin m)) : wordPerm w.reverse = (wordPerm w)⁻¹ := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih]

/-- Multiplying on the right by the permutation of a word adds at most as many inversions as the
word has letters. -/
theorem invCount_mul_wordPerm_le (u : Equiv.Perm (Fin (m + 1))) (w : List (Fin m)) :
    invCount (u * wordPerm w) ≤ invCount u + w.length := by
  induction w generalizing u with
  | nil => simp
  | cons i w ih =>
    rw [wordPerm_cons, ← mul_assoc, List.length_cons]
    have h1 := ih (u * adjSwap i)
    have h2 := invCount_mul_adjSwap_le u i
    omega

/-- The permutation of a word has at most as many inversions as the word has letters. -/
theorem invCount_wordPerm_le (w : List (Fin m)) : invCount (wordPerm w) ≤ w.length := by
  simpa using invCount_mul_wordPerm_le 1 w

/-- A word in the generators is reduced when its length is the number of inversions of its
permutation. -/
def IsReduced (w : List (Fin m)) : Prop := invCount (wordPerm w) = w.length

/-- The empty word is reduced. -/
theorem isReduced_nil : IsReduced ([] : List (Fin m)) := by simp [IsReduced]

/-- Every permutation of `Fin (m + 1)` is the permutation of a reduced word. -/
theorem exists_isReduced (v : Equiv.Perm (Fin (m + 1))) :
    ∃ w : List (Fin m), wordPerm w = v ∧ IsReduced w := by
  induction hk : invCount v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hv : v = 1
    · exact ⟨[], by simp [hv], isReduced_nil⟩
    · obtain ⟨i, hi⟩ := exists_descent_of_ne_one (v := v⁻¹) (by simpa using hv)
      have h1 := invCount_adjSwap_mul_of_gt (v := v) (i := i) hi
      obtain ⟨w, hw, hr⟩ := ih (invCount (adjSwap i * v)) (by omega) (adjSwap i * v) rfl
      refine ⟨i :: w, by simp [hw, ← mul_assoc], ?_⟩
      rw [IsReduced, wordPerm_cons, hw, ← mul_assoc, adjSwap_mul_self, one_mul,
        List.length_cons, ← hr, hw]
      omega

/-- The number of inversions is subadditive. -/
theorem invCount_mul_le (u v : Equiv.Perm (Fin (m + 1))) :
    invCount (u * v) ≤ invCount u + invCount v := by
  obtain ⟨w, rfl, hr⟩ := exists_isReduced v
  rw [hr]
  exact invCount_mul_wordPerm_le u w

/-- The two parts of a reduced word are reduced. -/
theorem IsReduced.of_append {u v : List (Fin m)} (h : IsReduced (u ++ v)) :
    IsReduced u ∧ IsReduced v := by
  have h1 := invCount_mul_le (wordPerm u) (wordPerm v)
  have h2 := invCount_wordPerm_le u
  have h3 := invCount_wordPerm_le v
  rw [IsReduced, wordPerm_append, List.length_append] at h
  exact ⟨by rw [IsReduced]; omega, by rw [IsReduced]; omega⟩

/-- A reduced word without its first letter is reduced. -/
theorem IsReduced.of_cons {i : Fin m} {w : List (Fin m)} (h : IsReduced (i :: w)) :
    IsReduced w :=
  (IsReduced.of_append (u := [i]) h).2

/-- The reverse of a reduced word is reduced. -/
theorem IsReduced.reverse {w : List (Fin m)} (h : IsReduced w) : IsReduced w.reverse := by
  rw [IsReduced, wordPerm_reverse, invCount_inv, List.length_reverse]
  exact h

/-- An adjacent transposition cancels itself on the left of a product. -/
@[simp] theorem adjSwap_mul_cancel_left (i : Fin m) (v : Equiv.Perm (Fin (m + 1))) :
    adjSwap i * (adjSwap i * v) = v := by
  rw [← mul_assoc, adjSwap_mul_self, one_mul]

/-- The braid relation of adjacent transpositions, on the left of a product. -/
theorem adjSwap_braid_assoc {i j : Fin m} (h : (i : ℕ) + 1 = j) (v : Equiv.Perm (Fin (m + 1))) :
    adjSwap i * (adjSwap j * (adjSwap i * v)) = adjSwap j * (adjSwap i * (adjSwap j * v)) := by
  rw [← mul_assoc, ← mul_assoc, adjSwap_braid h, mul_assoc, mul_assoc]

/-- The commutation of far adjacent transpositions, on the left of a product. -/
theorem adjSwap_comm_assoc {i j : Fin m} (h : (i : ℕ) + 2 ≤ j) (v : Equiv.Perm (Fin (m + 1))) :
    adjSwap i * (adjSwap j * v) = adjSwap j * (adjSwap i * v) := by
  rw [← mul_assoc, adjSwap_comm h, mul_assoc]

/-- An adjacent transposition fixes every point other than the two that it exchanges. -/
theorem adjSwap_apply_of_ne {i : Fin m} {a : Fin (m + 1)} (h1 : (a : ℕ) ≠ i)
    (h2 : (a : ℕ) ≠ i + 1) : adjSwap i a = a := by
  ext
  rw [adjSwap_val, if_neg h1, if_neg h2]

/-- The first letter of a reduced word is a left descent of its permutation. -/
theorem IsReduced.descent_of_cons {i : Fin m} {w : List (Fin m)} (h : IsReduced (i :: w)) :
    (wordPerm (i :: w))⁻¹ i.succ < (wordPerm (i :: w))⁻¹ i.castSucc := by
  have h1 := invCount_wordPerm_le w
  rw [IsReduced, wordPerm_cons, List.length_cons] at h
  rw [wordPerm_cons, mul_inv_rev, adjSwap_inv]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_succ, adjSwap_castSucc]
  rcases lt_trichotomy ((wordPerm w)⁻¹ i.castSucc) ((wordPerm w)⁻¹ i.succ) with h2 | h2 | h2
  · exact h2
  · simp [Fin.ext_iff] at h2
  · have := invCount_adjSwap_mul_of_gt h2
    omega

end Garside.Perm

/-!
## Matsumoto's lemma for braid relations

Let `σ : Fin m → M` be elements of a monoid that satisfy Artin's braid relations. Two reduced
words with the same permutation of `Fin (m + 1)` then have the same product in `M`.

* `Garside.Perm.matsumoto`: the statement above.
-/

open Equiv

namespace Garside.Perm

variable {m : ℕ}

section Matsumoto

variable {M : Type*} [Monoid M] {σ : Fin m → M}

/-- The inductive step of Matsumoto's lemma: two reduced words with the same permutation whose
first letters `i < j` differ have the same product, if this is known for shorter words. -/
theorem matsumoto_step
    (hcomm : ∀ i j : Fin m, (i : ℕ) + 2 ≤ j → σ i * σ j = σ j * σ i)
    (hbraid : ∀ i j : Fin m, (i : ℕ) + 1 = j → σ i * σ j * σ i = σ j * σ i * σ j) {k : ℕ}
    (IH : ∀ u v : List (Fin m), u.length = k → IsReduced u → IsReduced v →
      wordPerm u = wordPerm v → (u.map σ).prod = (v.map σ).prod)
    {i j : Fin m} (hij : i < j) {u v : List (Fin m)} (hu : IsReduced (i :: u))
    (hv : IsReduced (j :: v)) (hlen : u.length = k)
    (h : wordPerm (i :: u) = wordPerm (j :: v)) :
    σ i * (u.map σ).prod = σ j * (v.map σ).prod := by
  have hxi := hu.descent_of_cons
  have hxj := hv.descent_of_cons
  rw [← h] at hxj
  have hNx : invCount (wordPerm (i :: u)) = k + 1 := by rw [hu, List.length_cons, hlen]
  have hvlen : v.length = k := by
    have := hv
    rw [IsReduced, ← h, hNx, List.length_cons] at this
    omega
  have hpu : wordPerm u = adjSwap i * wordPerm (i :: u) := by simp
  have hpv : wordPerm v = adjSwap j * wordPerm (i :: u) := by rw [h]; simp
  generalize wordPerm (i :: u) = x at *
  have h1 : invCount (adjSwap i * x) + 1 = invCount x := invCount_adjSwap_mul_of_gt hxi
  have h1' : invCount (adjSwap j * x) + 1 = invCount x := invCount_adjSwap_mul_of_gt hxj
  by_cases far : (i : ℕ) + 2 ≤ j
  · have h2 : invCount (adjSwap j * (adjSwap i * x)) + 1 = invCount (adjSwap i * x) := by
      apply invCount_adjSwap_mul_of_gt
      rw [mul_inv_rev, adjSwap_inv]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      rw [adjSwap_apply_of_ne (i := i) (a := j.succ) (by simp; omega) (by simp; omega),
        adjSwap_apply_of_ne (i := i) (a := j.castSucc) (by simp; omega) (by simp; omega)]
      exact hxj
    obtain ⟨t, ht, htr⟩ := exists_isReduced (adjSwap j * (adjSwap i * x))
    rw [IsReduced, ht] at htr
    have e1 := IH u (j :: t) hlen hu.of_cons
      (by rw [IsReduced, wordPerm_cons, ht, adjSwap_mul_cancel_left, List.length_cons]; omega)
      (by rw [wordPerm_cons, ht, adjSwap_mul_cancel_left, hpu])
    have e2 := IH v (i :: t) hvlen hv.of_cons
      (by rw [IsReduced, wordPerm_cons, ht, adjSwap_comm_assoc far, adjSwap_mul_cancel_left,
        List.length_cons]; omega)
      (by rw [wordPerm_cons, ht, adjSwap_comm_assoc far, adjSwap_mul_cancel_left, hpv])
    rw [e1, e2, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc,
      ← mul_assoc, hcomm i j far]
  · have hj : (i : ℕ) + 1 = j := by
      have := Fin.lt_def.1 hij
      omega
    have hjc : j.castSucc = i.succ := by simp [Fin.ext_iff, hj]
    have hjs : adjSwap i j.succ = j.succ :=
      adjSwap_apply_of_ne (by simp; omega) (by simp; omega)
    have hic : adjSwap j i.castSucc = i.castSucc :=
      adjSwap_apply_of_ne (by simp; omega) (by simp; omega)
    rw [hjc] at hxj
    have h2 : invCount (adjSwap j * (adjSwap i * x)) + 1 = invCount (adjSwap i * x) := by
      apply invCount_adjSwap_mul_of_gt
      rw [mul_inv_rev, adjSwap_inv]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      rw [hjs, hjc, adjSwap_succ]
      exact hxj.trans hxi
    have h3 : invCount (adjSwap i * (adjSwap j * (adjSwap i * x))) + 1
        = invCount (adjSwap j * (adjSwap i * x)) := by
      apply invCount_adjSwap_mul_of_gt
      rw [mul_inv_rev, mul_inv_rev, adjSwap_inv, adjSwap_inv]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      rw [← hjc, adjSwap_castSucc, hjs, hic, adjSwap_castSucc]
      exact hxj
    obtain ⟨t, ht, htr⟩ := exists_isReduced (adjSwap i * (adjSwap j * (adjSwap i * x)))
    rw [IsReduced, ht] at htr
    have e1 := IH u (j :: i :: t) hlen hu.of_cons
      (by rw [IsReduced, wordPerm_cons, wordPerm_cons, ht, adjSwap_mul_cancel_left,
        adjSwap_mul_cancel_left, List.length_cons, List.length_cons]; omega)
      (by rw [wordPerm_cons, wordPerm_cons, ht, adjSwap_mul_cancel_left,
        adjSwap_mul_cancel_left, hpu])
    have e2 := IH v (i :: j :: t) hvlen hv.of_cons
      (by rw [IsReduced, wordPerm_cons, wordPerm_cons, ht, adjSwap_braid_assoc hj,
        adjSwap_mul_cancel_left, adjSwap_mul_cancel_left, List.length_cons,
        List.length_cons]; omega)
      (by rw [wordPerm_cons, wordPerm_cons, ht, adjSwap_braid_assoc hj,
        adjSwap_mul_cancel_left, adjSwap_mul_cancel_left, hpv])
    rw [e1, e2]
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, ← mul_assoc, hbraid i j hj, mul_assoc, mul_assoc]

/-- **Matsumoto's lemma** for the symmetric group: in a monoid whose elements `σ i` satisfy the
braid relations, two reduced words with the same permutation have the same product. -/
theorem matsumoto
    (hcomm : ∀ i j : Fin m, (i : ℕ) + 2 ≤ j → σ i * σ j = σ j * σ i)
    (hbraid : ∀ i j : Fin m, (i : ℕ) + 1 = j → σ i * σ j * σ i = σ j * σ i * σ j)
    {u v : List (Fin m)} (hu : IsReduced u) (hv : IsReduced v)
    (h : wordPerm u = wordPerm v) : (u.map σ).prod = (v.map σ).prod := by
  induction hk : u.length generalizing u v with
  | zero =>
    have hu' : u = [] := List.length_eq_zero_iff.1 hk
    subst hu'
    have hv' : v = [] := by
      rw [IsReduced, ← h, wordPerm_nil, invCount_one] at hv
      exact List.length_eq_zero_iff.1 hv.symm
    rw [hv']
  | succ k ih =>
    have hvlen : v.length = k + 1 := by rw [← hv, ← h, hu, hk]
    obtain ⟨i, u, rfl⟩ := List.exists_cons_of_length_eq_add_one hk
    obtain ⟨j, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hvlen
    have hk' : u.length = k := by simpa using hk
    have IH : ∀ u v : List (Fin m), u.length = k → IsReduced u → IsReduced v →
        wordPerm u = wordPerm v → (u.map σ).prod = (v.map σ).prod :=
      fun u v hl hu hv h => ih hu hv h hl
    simp only [List.map_cons, List.prod_cons]
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact matsumoto_step hcomm hbraid IH hij hu hv hk' h
    · rw [IH u v hk' hu.of_cons hv.of_cons (by simpa using h)]
    · have hvk : v.length = k := by simpa using hvlen
      exact (matsumoto_step hcomm hbraid IH hij hv hu hvk h.symm).symm

end Matsumoto

end Garside.Perm
