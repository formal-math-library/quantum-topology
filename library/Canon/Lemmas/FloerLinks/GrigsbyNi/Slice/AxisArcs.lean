/-
A pairing of permutations along the exchanges that keep to one side of the diagonal.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Permutations with arcs over the diagonal

Read a permutation `y` of `Fin (n + 1)` as arcs from `i` to `y i`.  An arc move exchanges the
ends of two arcs `a < b` with `y b < y a`, both on one side of the diagonal, with no arc between.
The greatest index lying under two arcs singles out those two arcs; exchanging their ends pairs
all permutations except those with `i ≤ y i + 1` for all `i`.  The key built from this index and
the two arcs does not grow along moves, and a move keeping it keeps the pairing's side unless it
is the exchange of the pair itself (`IsArcMove.key_cases`).  The permutations left over correspond
to the sets of indices below `n` (`exists_isFlatArcs`).

## Main declarations

* `FloerLinks.GrigsbyNi.IsArcMove`, `openArcs`, `arcKey`, `IsNested`, `IsFlatArcs`.
* `FloerLinks.GrigsbyNi.IsArcMove.key_cases`, `exists_isFlatArcs`.
-/

open Finset Equiv

namespace FloerLinks.GrigsbyNi

variable {n : ℕ} {y z : Perm (Fin (n + 1))} {a b t p q : Fin (n + 1)}

/-- The exchange at `a < b` keeps to one side of the diagonal and has no arc between. -/
structure IsArcMove (y : Perm (Fin (n + 1))) (a b : Fin (n + 1)) : Prop where
  /-- The first arc starts first. -/
  lt : a < b
  /-- The first arc ends last. -/
  down : y b < y a
  /-- Both arcs are on one side of the diagonal. -/
  side : b ≤ y b ∨ y a ≤ a
  /-- No arc lies between. -/
  empty : ∀ i, a < i → i < b → ¬ (y b < y i ∧ y i < y a)

/-- The arcs over an index, an arc of length zero lying over its own. -/
def openArcs (y : Perm (Fin (n + 1))) (t : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  univ.filter fun i => i ≤ t ∧ t ≤ y i

/-- The arcs over an index. -/
theorem mem_openArcs {i : Fin (n + 1)} : i ∈ openArcs y t ↔ i ≤ t ∧ t ≤ y i := by
  simp [openArcs]

/-- Over an index there is one arc more than there are arcs back across it. -/
theorem card_openArcs (y : Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    (openArcs y t).card = 1 + (univ.filter fun i => t < i ∧ y i < t).card := by
  have h1 : (univ.filter fun i => i ≤ t).card = (t : ℕ) + 1 := by
    rw [show (univ.filter fun i => i ≤ t) = Iic t by ext i; simp, Fin.card_Iic]
  have h2 : (univ.filter fun i => y i < t).card = (t : ℕ) := by
    rw [show (univ.filter fun i => y i < t) = (Iio t).map y.symm.toEmbedding by
      ext i; simp, card_map, Fin.card_Iio]
  have h3 : (openArcs y t).card + (univ.filter fun i => i ≤ t ∧ y i < t).card =
      (univ.filter fun i => i ≤ t).card := by
    rw [openArcs, ← card_union_of_disjoint (disjoint_filter.2 fun i _ h h' => not_lt.2 h.2 h'.2)]
    congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  have h4 : (univ.filter fun i => i ≤ t ∧ y i < t).card +
      (univ.filter fun i => t < i ∧ y i < t).card = (univ.filter fun i => y i < t).card := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun i _ h h' => not_lt.2 h.1 h'.1)]
    congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  omega

/-- A permutation all of whose backward arcs have length one. -/
def IsFlatArcs (y : Perm (Fin (n + 1))) : Prop := ∀ i : Fin (n + 1), (i : ℕ) ≤ y i + 1

/-- The flat permutations are those with one arc at most over every index. -/
theorem isFlatArcs_iff : IsFlatArcs y ↔ ∀ t, (openArcs y t).card ≤ 1 := by
  constructor
  · intro h t
    rw [card_openArcs, filter_eq_empty_iff.2 fun i _ hi => by have := h i; omega]
    simp
  · intro h i
    by_contra hlt
    have hs : (y i : ℕ) + 1 < n + 1 := by omega
    have hc := h ⟨y i + 1, hs⟩
    rw [card_openArcs] at hc
    have : (univ.filter fun j =>
        (⟨y i + 1, hs⟩ : Fin (n + 1)) < j ∧ y j < ⟨y i + 1, hs⟩).card ≥ 1 :=
      card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, Fin.lt_def.2 (by simp only; omega),
        Fin.lt_def.2 (by simp only; omega)⟩⟩
    omega

/-- `t` is the greatest index under two arcs, and these are `p < q`. -/
structure IsLastPair (y : Perm (Fin (n + 1))) (t p q : Fin (n + 1)) : Prop where
  /-- The arcs in their order. -/
  lt : p < q
  /-- The two arcs are those over the index. -/
  arcs : openArcs y t = {p, q}
  /-- Beyond the index there is one arc at most. -/
  last : ∀ s, t < s → (openArcs y s).card ≤ 1

/-- A permutation that is not flat has a last pair. -/
theorem exists_isLastPair (h : ¬ IsFlatArcs y) : ∃ t p q, IsLastPair y t p q := by
  rw [isFlatArcs_iff] at h
  push Not at h
  obtain ⟨t, ht, hmax⟩ := (univ.filter fun t => 1 < (openArcs y t).card).exists_max_image id (by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩)
  have ht := (mem_filter.1 ht).2
  have hlast : ∀ s, t < s → (openArcs y s).card ≤ 1 := fun s hs => by
    by_contra! hc
    exact not_le.2 hs (hmax s (mem_filter.2 ⟨mem_univ _, hc⟩))
  have hle : (openArcs y t).card ≤ 2 := by
    by_cases htn : (t : ℕ) + 1 < n + 1
    · have hsub : openArcs y t ⊆ insert (y.symm t) (openArcs y ⟨t + 1, htn⟩) := fun i hi => by
        obtain ⟨h1, h2⟩ := mem_openArcs.1 hi
        by_cases he : y i = t
        · exact mem_insert.2 (Or.inl (by rw [← he, Equiv.symm_apply_apply]))
        · refine mem_insert_of_mem (mem_openArcs.2 ⟨Fin.le_def.2 ?_, Fin.le_def.2 ?_⟩) <;>
            simp only <;> omega
      have := (card_le_card hsub).trans (card_insert_le _ _)
      have := hlast ⟨t + 1, htn⟩ (Fin.lt_def.2 (by simp))
      omega
    · have hsub : openArcs y t ⊆ {y.symm t} := fun i hi => by
        obtain ⟨-, h2⟩ := mem_openArcs.1 hi
        have := (y i).isLt
        rw [mem_singleton, show t = y i from Fin.ext (by omega), Equiv.symm_apply_apply]
      exact (card_le_card hsub).trans (by simp)
  obtain ⟨p, q, hne, hpq⟩ := card_eq_two.1 (le_antisymm hle ht)
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact ⟨t, p, q, h', hpq, hlast⟩
  · exact ⟨t, q, p, h', by rw [hpq, pair_comm], hlast⟩

namespace IsLastPair

variable (h : IsLastPair y t p q)

include h

/-- The first arc is over the index. -/
theorem mem_left : p ≤ t ∧ t ≤ y p := mem_openArcs.1 (by simp [h.arcs])

/-- The second arc is over the index. -/
theorem mem_right : q ≤ t ∧ t ≤ y q := mem_openArcs.1 (by simp [h.arcs])

/-- No other arc is over the index. -/
theorem eq_or_eq {i : Fin (n + 1)} (h₁ : i ≤ t) (h₂ : t ≤ y i) : i = p ∨ i = q := by
  have : i ∈ openArcs y t := mem_openArcs.2 ⟨h₁, h₂⟩
  simpa [h.arcs] using this

/-- The index is under two arcs. -/
theorem two : 2 ≤ (openArcs y t).card := by rw [h.arcs, card_pair h.lt.ne]

/-- The last pair is unique. -/
theorem unique {t' p' q' : Fin (n + 1)} (h' : IsLastPair y t' p' q') :
    t = t' ∧ p = p' ∧ q = q' := by
  obtain rfl : t = t' := le_antisymm
    (not_lt.1 fun hlt => by have := h'.last _ hlt; have := h.two; omega)
    (not_lt.1 fun hlt => by have := h.last _ hlt; have := h'.two; omega)
  have hp := h.eq_or_eq h'.mem_left.1 h'.mem_left.2
  have hq := h.eq_or_eq h'.mem_right.1 h'.mem_right.2
  have := h.lt
  have := h'.lt
  refine ⟨rfl, ?_, ?_⟩ <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

end IsLastPair

/-- The key of an index: the index first, then the arcs over it, nearer ones lower. -/
def arcRank (y : Perm (Fin (n + 1))) (t : Fin (n + 1)) : ℕ :=
  (t : ℕ) * (2 * n + 2) + (2 * n + 1 - ∑ i ∈ openArcs y t, (i : ℕ)) + 1

/-- The key of a permutation: zero for the flat ones. -/
def arcKey (y : Perm (Fin (n + 1))) : ℕ :=
  (univ.filter fun t => 2 ≤ (openArcs y t).card).sup (arcRank y)

/-- The key of a permutation with a last pair. -/
theorem IsLastPair.arcKey_eq (h : IsLastPair y t p q) : arcKey y = arcRank y t := by
  refine le_antisymm (Finset.sup_le fun s hs => ?_)
    (Finset.le_sup (mem_filter.2 ⟨mem_univ _, h.two⟩))
  rcases eq_or_lt_of_le (not_lt.1 fun hlt : t < s => by
    have := h.last _ hlt; have := (mem_filter.1 hs).2; omega : s ≤ t) with rfl | hlt
  · exact le_rfl
  · have hlt' : (s : ℕ) + 1 ≤ t := by omega
    have := Nat.mul_le_mul_right (2 * n + 2) hlt'
    rw [add_mul, one_mul] at this
    unfold arcRank
    omega

/-- The flat permutations have key zero, the others a positive one. -/
theorem arcKey_eq_zero_iff : arcKey y = 0 ↔ IsFlatArcs y := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨t, p, q, hp⟩ := exists_isLastPair hf
    rw [hp.arcKey_eq, arcRank] at h
    omega
  · intro h
    rw [isFlatArcs_iff] at h
    rw [arcKey, filter_eq_empty_iff.2 fun t _ ht => by have := h t; omega, sup_empty, bot_eq_zero]

/-- The first arc of the last pair ends last. -/
def IsNested (y : Perm (Fin (n + 1))) : Prop := ∃ t p q, IsLastPair y t p q ∧ y q < y p

/-- Being nested is read on any last pair. -/
theorem IsLastPair.isNested_iff (h : IsLastPair y t p q) : IsNested y ↔ y q < y p := by
  refine ⟨?_, fun h' => ⟨t, p, q, h, h'⟩⟩
  rintro ⟨t', p', q', h', hn⟩
  obtain ⟨-, rfl, rfl⟩ := h.unique h'
  exact hn

/-- The arcs over the index keep their ends under an exchange elsewhere. -/
theorem IsLastPair.of_openArcs_eq (h : IsLastPair y t p q) (h₁ : openArcs z t = openArcs y t)
    (h₂ : ∀ s, t < s → (openArcs z s).card ≤ 1) : IsLastPair z t p q :=
  ⟨h.lt, h₁.trans h.arcs, h₂⟩

/-- Exchanging the pair gives the same pair, turned over. -/
theorem IsLastPair.mul_swap (h : IsLastPair y t p q) : IsLastPair (y * swap p q) t p q := by
  obtain ⟨⟨hp, hp'⟩, hq, hq'⟩ := And.intro h.mem_left h.mem_right
  refine h.of_openArcs_eq ?_ fun s hs => ?_
  · ext i
    simp only [mem_openArcs, Perm.mul_apply]
    rcases eq_or_ne i p with rfl | hip
    · rw [swap_apply_left]; exact ⟨fun _ => ⟨hp, hp'⟩, fun _ => ⟨hp, hq'⟩⟩
    rcases eq_or_ne i q with rfl | hiq
    · rw [swap_apply_right]; exact ⟨fun _ => ⟨hq, hq'⟩, fun _ => ⟨hq, hp'⟩⟩
    rw [swap_apply_of_ne_of_ne hip hiq]
  · have h2 := h.last s hs
    rw [card_openArcs] at h2 ⊢
    refine le_trans (Nat.add_le_add_left (card_le_card fun i hi => ?_) 1) h2
    obtain ⟨hi₁, hi₂⟩ := (mem_filter.1 hi).2
    rw [Perm.mul_apply] at hi₂
    refine mem_filter.2 ⟨mem_univ _, hi₁, ?_⟩
    rcases eq_or_ne i p with rfl | hip
    · omega
    rcases eq_or_ne i q with rfl | hiq
    · omega
    rwa [swap_apply_of_ne_of_ne hip hiq] at hi₂

/-- **The pair itself is a move** from the nested side. -/
theorem IsLastPair.isArcMove (h : IsLastPair y t p q) (hn : y q < y p) : IsArcMove y p q := by
  obtain ⟨⟨hp, hp'⟩, hq, hq'⟩ := And.intro h.mem_left h.mem_right
  refine ⟨h.lt, hn, Or.inl (hq.trans hq'), fun i hi hi' hv => ?_⟩
  rcases h.eq_or_eq ((hi'.le).trans hq) (hq'.trans hv.1.le) with rfl | rfl
  · exact lt_irrefl _ hi
  · exact lt_irrefl _ hi'

/-- A flat permutation has no move. -/
theorem IsFlatArcs.not_isArcMove (h : IsFlatArcs y) : ¬ IsArcMove y a b := by
  intro hm
  obtain ⟨hlt, hd, hs, -⟩ := hm
  rcases hs with hs | hs
  · have hc := (isFlatArcs_iff.1 h) b
    have : ({a, b} : Finset _) ⊆ openArcs y b := fun i hi => by
      rw [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> rw [mem_openArcs] <;> omega
    have := (card_le_card this).trans hc
    rw [card_pair hlt.ne] at this
    omega
  · have := h b
    omega

/-- An exchange on the upper side keeps the number of arcs over each index. -/
theorem card_openArcs_mul_swap (hab : a < b) (hd : y b < y a) (hs : b ≤ y b) (s : Fin (n + 1)) :
    (openArcs (y * swap a b) s).card = (openArcs y s).card := by
  have key : ∀ z : Perm (Fin (n + 1)), (openArcs z s).card =
      (if a ≤ s ∧ s ≤ z a then 1 else 0) + (if b ≤ s ∧ s ≤ z b then 1 else 0) +
        ((univ \ {a, b}).filter fun i => i ≤ s ∧ s ≤ z i).card := fun z => by
    rw [openArcs, card_filter, card_filter, ← Finset.sum_sdiff (subset_univ {a, b}),
      sum_pair hab.ne]
    omega
  rw [key, key y, filter_congr (q := fun i => i ≤ s ∧ s ≤ y i) fun i hi => by
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hi
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hi.2.1 hi.2.2]]
  congr 1
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right]
  split_ifs <;> omega

/-- **The key does not grow along a move, and a move keeping it keeps the side unless it is the
exchange of the pair.** -/
theorem IsArcMove.key_cases (hm : IsArcMove y a b) :
    arcKey (y * swap a b) < arcKey y ∨
      (arcKey (y * swap a b) = arcKey y ∧
        ((IsNested y ↔ IsNested (y * swap a b)) ∨
          ∃ t p q, IsLastPair y t p q ∧ y q < y p ∧ y * swap a b = y * swap p q)) := by
  obtain ⟨t, p, q, h⟩ := exists_isLastPair (y := y) fun hf => hf.not_isArcMove hm
  obtain ⟨hab, hd, hs, -⟩ := hm
  obtain ⟨⟨hp, hp'⟩, hq, hq'⟩ := And.intro h.mem_left h.mem_right
  -- exchanges away from the pair
  have away : IsLastPair (y * swap a b) t p q → (a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q) →
      arcKey (y * swap a b) = arcKey y ∧ (IsNested y ↔ IsNested (y * swap a b)) := by
    rintro hz ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨?_, ?_⟩
    · rw [hz.arcKey_eq, h.arcKey_eq, arcRank, arcRank, hz.arcs, h.arcs]
    · rw [hz.isNested_iff, h.isNested_iff, Perm.mul_apply, Perm.mul_apply,
        swap_apply_of_ne_of_ne h₁.symm h₃.symm, swap_apply_of_ne_of_ne h₂.symm h₄.symm]
  rcases hs with hs | hs
  · -- on the upper side
    have hc := card_openArcs_mul_swap hab hd hs
    have hbt : b ≤ t := not_lt.1 fun hlt => by
      have h1 := h.last _ hlt
      have hsub : ({a, b} : Finset _) ⊆ openArcs y b := fun i hi => by
        rw [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> rw [mem_openArcs] <;> omega
      have := (card_le_card hsub).trans h1
      rw [card_pair hab.ne] at this
      omega
    have hlast : ∀ s, t < s → (openArcs (y * swap a b) s).card ≤ 1 := fun s hst => by
      rw [hc]; exact h.last s hst
    by_cases hyb : t ≤ y b
    · -- both arcs are over the index
      right
      have ha := h.eq_or_eq (hab.le.trans hbt) (hyb.trans hd.le)
      have hb := h.eq_or_eq hbt hyb
      have hpq := h.lt
      obtain rfl : a = p := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
      obtain rfl : b = q := by rcases hb with rfl | rfl <;> omega
      refine ⟨?_, Or.inr ⟨t, a, b, h, hd, rfl⟩⟩
      rw [h.mul_swap.arcKey_eq, h.arcKey_eq, arcRank, arcRank, h.mul_swap.arcs, h.arcs]
    by_cases hya : t ≤ y a
    · -- the second arc takes the place of the first
      left
      have hz : openArcs (y * swap a b) t = insert b ((openArcs y t).erase a) := by
        ext i
        simp only [mem_openArcs, mem_insert, mem_erase, Perm.mul_apply]
        rcases eq_or_ne i a with rfl | hia
        · rw [swap_apply_left]; omega
        rcases eq_or_ne i b with rfl | hib
        · rw [swap_apply_right]; omega
        rw [swap_apply_of_ne_of_ne hia hib]
        simp [hia, hib]
      have hbn : b ∉ (openArcs y t).erase a := fun hb =>
        hyb (mem_openArcs.1 (mem_of_mem_erase hb)).2
      obtain ⟨t', p', q', h'⟩ := exists_isLastPair (y := y * swap a b) fun hf => by
        have h1 := (isFlatArcs_iff.1 hf) t; have := h.two; rw [hc] at h1; omega
      obtain rfl : t' = t := le_antisymm
        (not_lt.1 fun hlt => by have := hlast _ hlt; have := h'.two; omega)
        (not_lt.1 fun hlt => by have h1 := h'.last _ hlt; have := h.two; rw [hc] at h1; omega)
      rw [h'.arcKey_eq, h.arcKey_eq, arcRank, arcRank, hz, sum_insert hbn]
      have hsum := add_sum_erase (openArcs y t') (fun i => (i : ℕ))
        (mem_openArcs.2 ⟨hab.le.trans hbt, hya⟩)
      have htot : ∑ i ∈ openArcs y t', (i : ℕ) ≤ 2 * n := by
        rw [h.arcs, sum_pair h.lt.ne]; omega
      have := hsum
      omega
    · -- neither is over the index
      right
      have hz : openArcs (y * swap a b) t = openArcs y t := by
        ext i
        simp only [mem_openArcs, Perm.mul_apply]
        rcases eq_or_ne i a with rfl | hia
        · rw [swap_apply_left]; omega
        rcases eq_or_ne i b with rfl | hib
        · rw [swap_apply_right]; omega
        rw [swap_apply_of_ne_of_ne hia hib]
      obtain ⟨h1, h2⟩ := away (h.of_openArcs_eq hz hlast) (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; omega))
      exact ⟨h1, Or.inl h2⟩
  · -- on the lower side
    have hsub : ∀ s, openArcs (y * swap a b) s = (openArcs y s).erase a := fun s => by
      ext i
      simp only [mem_openArcs, mem_erase, Perm.mul_apply]
      rcases eq_or_ne i a with rfl | hia
      · rw [swap_apply_left]; omega
      rcases eq_or_ne i b with rfl | hib
      · rw [swap_apply_right]; omega
      rw [swap_apply_of_ne_of_ne hia hib]
      simp [hia]
    have hlast : ∀ s, t < s → (openArcs (y * swap a b) s).card ≤ 1 := fun s hst => by
      rw [hsub]; exact (card_erase_le).trans (h.last s hst)
    by_cases hat : a ∈ openArcs y t
    · left
      rw [arcKey, h.arcKey_eq, Finset.sup_lt_iff (by rw [bot_eq_zero]; unfold arcRank; omega)]
      intro s hs'
      have hs' := (mem_filter.1 hs').2
      rcases lt_trichotomy s t with hlt | rfl | hlt
      · have hlt' : (s : ℕ) + 1 ≤ t := by omega
        have := Nat.mul_le_mul_right (2 * n + 2) hlt'
        rw [add_mul, one_mul] at this
        unfold arcRank
        omega
      · rw [hsub, card_erase_of_mem hat, h.arcs, card_pair h.lt.ne] at hs'
        omega
      · have := hlast s hlt; omega
    · right
      have hz := h.of_openArcs_eq (by rw [hsub, erase_eq_of_notMem hat]) hlast
      obtain ⟨h1, h2⟩ := away hz (by
        rw [h.arcs, mem_insert, mem_singleton] at hat
        push Not at hat
        refine ⟨hat.1, hat.2, ?_, ?_⟩ <;> (intro e; subst e; omega))
      exact ⟨h1, Or.inl h2⟩

/-- The backward arcs of a permutation, by the index where they end. -/
def backSteps (y : Perm (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun k => y k.succ = k.castSucc

/-- A backward arc is added beyond all others by exchanging two values. -/
theorem IsFlatArcs.swap_mul {k : Fin n} (hy : IsFlatArcs y)
    (hfix : ∀ i : Fin (n + 1), (k : ℕ) < i → y i = i) :
    IsFlatArcs (swap k.castSucc k.succ * y) ∧
      backSteps (swap k.castSucc k.succ * y) = insert k (backSteps y) ∧
      ∀ i : Fin (n + 1), (k : ℕ) + 1 < i → (swap k.castSucc k.succ * y) i = i := by
  classical
  have hks : y k.succ = k.succ := hfix _ (by simp)
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · have := hy i
    rcases eq_or_ne (y i) k.succ with e | e
    · obtain rfl : i = k.succ := y.injective (e.trans hks.symm)
      rw [Perm.mul_apply, e, swap_apply_right]
      simp
    rw [Perm.mul_apply]
    rcases eq_or_ne (y i) k.castSucc with e' | e'
    · rw [e', swap_apply_left]; rw [e'] at this; simp at this ⊢; omega
    · rwa [swap_apply_of_ne_of_ne e' e]
  · ext j
    rw [mem_insert, backSteps, mem_filter, backSteps, mem_filter]
    simp only [mem_univ, true_and, Perm.mul_apply]
    rcases eq_or_ne j k with rfl | hjk
    · simp [hks]
    have h1 : y j.succ ≠ k.succ := fun e => hjk (Fin.succ_inj.1 (y.injective (e.trans hks.symm)))
    rcases eq_or_ne (y j.succ) k.castSucc with e' | e'
    · rw [e', swap_apply_left]
      simp only [hjk, false_or, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro h
        exfalso
        -- the end of an arc is fixed beyond the greatest step
        have hj := hfix j.succ (by simp only [Fin.val_succ]; omega)
        rw [hj] at e'
        simp [Fin.ext_iff] at e'
        omega
      · intro h
        exact absurd (Fin.ext h.symm) hjk
    · rw [swap_apply_of_ne_of_ne e' h1]
      simp [hjk]
  · rw [Perm.mul_apply, hfix i (by omega), swap_apply_of_ne_of_ne] <;>
    · intro e; rw [e] at hi; simp at hi

/-- The flat permutations with the given backward arcs, built one index after the other. -/
theorem exists_isFlatArcs (S : Finset (Fin n)) :
    ∃ y : Perm (Fin (n + 1)), IsFlatArcs y ∧ backSteps y = S ∧
      ∀ i : Fin (n + 1), (∀ k ∈ S, (k : ℕ) + 1 < i) → y i = i := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨1, fun i => by simp, by ext k; simp [backSteps, Fin.ext_iff], fun i _ => rfl⟩
  | insert k S hk ih =>
    obtain ⟨y, hf, hS, hfix⟩ := ih
    obtain ⟨h1, h2, h3⟩ := hf.swap_mul (k := k) fun i hi => hfix i fun j hj => by
      have := hk j hj; omega
    exact ⟨_, h1, hS ▸ h2, fun i hi => h3 i (hi k (mem_insert_self _ _))⟩

/-- A flat permutation is determined by its backward arcs. -/
theorem IsFlatArcs.ext (hy : IsFlatArcs y) (hz : IsFlatArcs z) (h : backSteps y = backSteps z) :
    y = z := by
  classical
  -- off the steps both are increasing
  have hlo : ∀ x : Perm (Fin (n + 1)), IsFlatArcs x → ∀ i j, i < j → x j < x i →
      (x j : ℕ) + 1 = j := fun x hx i j hij hd => by
    have h1 := hx j
    by_contra hne
    have hc := (isFlatArcs_iff.1 hx) j
    have hsub : ({i, j} : Finset _) ⊆ openArcs x j := fun k hk => by
      rw [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> rw [mem_openArcs] <;> omega
    have := (card_le_card hsub).trans hc
    rw [card_pair hij.ne] at this
    omega
  have hmem : ∀ (x : Perm (Fin (n + 1))) i, (x i : ℕ) + 1 = i →
      ∃ k ∈ backSteps x, (k : Fin n).succ = i := fun x i hi => by
    have hin := i.isLt
    exact ⟨⟨x i, by omega⟩, mem_filter.2 ⟨mem_univ _, by
      rw [show (⟨x i, by omega⟩ : Fin n).succ = i from Fin.ext hi]
      exact Fin.ext rfl⟩, Fin.ext hi⟩
  have hval : ∀ x : Perm (Fin (n + 1)), ∀ k ∈ backSteps x, x (k : Fin n).succ = k.castSucc :=
    fun x k hk => (mem_filter.1 hk).2
  by_contra hne
  obtain ⟨i, hi, hmin⟩ := (univ.filter fun i => y i ≠ z i).exists_min_image id (by
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hne
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩)
  have hi := (mem_filter.1 hi).2
  -- the values of the earlier indices agree, so the two values go to later ones
  have key : ∀ x x' : Perm (Fin (n + 1)), IsFlatArcs x → IsFlatArcs x' →
      backSteps x = backSteps x' →
      (∀ j, j < i → x j = x' j) → x i < x' i → False := by
    intro x x' hx hx' he hlt hd
    have hji : i < x'.symm (x i) := by
      rcases lt_trichotomy (x'.symm (x i)) i with h' | h' | h'
      · have h2 := hlt _ h'
        rw [Equiv.apply_symm_apply] at h2
        exact absurd (x.injective h2) h'.ne
      · have := congrArg x' h'
        rw [Equiv.apply_symm_apply] at this
        exact absurd this hd.ne
      · exact h'
    obtain ⟨k, hk, hk'⟩ := hmem x' (x'.symm (x i))
      (hlo x' hx' i _ hji (by rwa [Equiv.apply_symm_apply]))
    have h1 := hval x' k hk
    rw [hk', Equiv.apply_symm_apply] at h1
    have h2 := hval x k (he ▸ hk)
    rw [← h1] at h2
    have := x.injective h2
    omega
  have hagree : ∀ j, j < i → y j = z j := fun j hj => by
    by_contra hjne
    exact not_le.2 hj (hmin j (mem_filter.2 ⟨mem_univ _, hjne⟩))
  rcases lt_or_gt_of_ne hi with hd | hd
  · exact key y z hy hz h hagree hd
  · exact key z y hz hy h.symm (fun j hj => (hagree j hj).symm) hd

end FloerLinks.GrigsbyNi
