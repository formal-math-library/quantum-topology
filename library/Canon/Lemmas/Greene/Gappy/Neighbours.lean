/-
The smaller neighbours of a gappy standard vector.
-/
import Canon.Lemmas.Greene.Gappy.OneGap

/-!
# The neighbours of the gappy vector

In a standard basis with one gappy vector `v_g`, of support `{k} ∪ [j, g)`, every smaller
neighbour of `v_g` other than `v_k` and `v_{k+1}` abuts one of these two at their end at `v_g`.
This leaves `v_{k+2}` when it has norm two and `j = k + 2`, and vectors supported from `k` when
all below `k + 1` have norm two.  It follows that at most the vector of index `j + 1` among those
between `j` and `g` has norm at least three.

## Main definitions

* `Greene.Gappy.IsGapped`: a graph with one gap, and the two facts of Lemma 7.1.

## Main statements

* `Greene.Gappy.IsGapped.pairing_gap`: the pairing of a smaller vector with `v_g`.
* `Greene.Gappy.IsGapped.neighbour_cases`: the smaller neighbours of `v_g`.
* `Greene.Gappy.IsGapped.low_of_big_lt`, `low_gap_le`, `big_above_cases`: the vectors of norm at
  least three between `k + 1` and `g`.
-/

namespace Greene.Gappy

open Finset
open JustRight (Big SmallBelow)
open IsUnbreakableGraph (adj_iff_of_justRight reach_iff_of_justRight adj_gap)

/-- A graph with one gappy vector, in the situation of Greene's Lemma 7.1. -/
structure IsGapped (supp : ℕ → Finset ℕ) (low : ℕ → ℕ) (g k j n : ℕ) : Prop where
  /-- The graph properties. -/
  graph : IsUnbreakableGraph supp n
  /-- The supports. -/
  oneGap : HasOneGap supp low g k j n
  /-- The vector after the gap has norm at least three. -/
  heavy_succ : Heavy supp (k + 1)
  /-- The two sides of the gap are not connected below `g`. -/
  sep : ¬ Reach supp (g - 1) k (k + 1)

namespace IsGapped

variable {supp : ℕ → Finset ℕ} {low : ℕ → ℕ} {g k j n : ℕ} (h : IsGapped supp low g k j n)
include h

/-- The bounds on `g`, `k` and `j`. -/
theorem bounds : g ≤ n ∧ 1 ≤ k ∧ k + 1 < j ∧ j < g :=
  ⟨h.oneGap.1, h.oneGap.2.1, h.oneGap.2.2.1, h.oneGap.2.2.2.1⟩

/-- The support of the gappy vector. -/
theorem supp_gap : supp g = insert k (Ico j g) := h.oneGap.2.2.2.2.1

/-- The other supports are intervals. -/
theorem eq_Ico {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hne : i ≠ g) :
    low i < i ∧ supp i = Ico (low i) i :=
  h.oneGap.2.2.2.2.2 i hi hin hne

/-- The supports below `g` are intervals. -/
theorem eq_Ico_below : ∀ i, 1 ≤ i → i ≤ g - 1 → low i < i ∧ supp i = Ico (low i) i :=
  fun i hi hig => h.eq_Ico hi (by have := h.bounds; omega) (by omega)

/-- The vectors below `g` form an intersection graph. -/
theorem below : JustRight.IsIntersectionGraph low (g - 1) :=
  h.graph.isIntersectionGraph_below h.oneGap le_rfl

/-- Norm at least three of a vector other than the gappy one. -/
theorem heavy_iff {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hne : i ≠ g) :
    Heavy supp i ↔ Big low i :=
  heavy_iff_of_eq_Ico (h.eq_Ico hi hin hne).2

/-- The gappy vector has norm at least three. -/
theorem heavy_gap : Heavy supp g := by
  obtain ⟨hgn, -, hkj, hjg⟩ := h.bounds
  exact one_lt_card.2 ⟨k, by rw [h.supp_gap]; exact mem_insert_self _ _, j,
    by rw [h.supp_gap]; simp [hjg], by omega⟩

/-- The vector after the gap, by its first support index. -/
theorem big_succ : Big low (k + 1) :=
  (h.heavy_iff (by omega) (by have := h.bounds; omega) (by have := h.bounds; omega)).1 h.heavy_succ

/-- Adjacency below `g`. -/
theorem adj_iff_below {a b : ℕ} (ha : 1 ≤ a) (hag : a < g) (hb : 1 ≤ b) (hbg : b < g) :
    Adj supp a b ↔ JustRight.Adj low a b :=
  adj_iff_of_justRight h.eq_Ico_below ha (by omega) hb (by omega)

/-- The two sides of the gap are not connected below `g`, by first support indices. -/
theorem not_reach : ¬ JustRight.Reach low (g - 1) k (k + 1) := fun hr =>
  h.sep ((reach_iff_of_justRight h.eq_Ico_below le_rfl).2 hr)

/-- The sides of the gap are not adjacent. -/
theorem not_adj_sides : ¬ JustRight.Adj low k (k + 1) := fun e => by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  exact h.not_reach (.of_adj e hk (by omega) (by omega) (by omega))

/-- The pairing of a smaller vector with the gappy one. -/
theorem pairing_gap {i : ℕ} (hi : 1 ≤ i) (hig : i < g) :
    pairing supp i g = ((i - max (low i) j : ℕ) : ℤ) + (if low i ≤ k ∧ k < i then 1 else 0) -
      (if i = k ∨ j ≤ i then 1 else 0) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  obtain ⟨hlt, hsi⟩ := h.eq_Ico hi (by omega) (by omega)
  have hmem : i ∈ supp g ↔ i = k ∨ j ≤ i := by
    rw [h.supp_gap]; simp only [mem_insert, mem_Ico]; omega
  rw [pairing, if_congr hmem rfl rfl]
  congr 1
  by_cases hc : low i ≤ k ∧ k < i
  · have he : supp i ∩ supp g = insert k (Ico (max (low i) j) i) := by
      ext x; simp only [hsi, h.supp_gap, mem_inter, mem_insert, mem_Ico]; omega
    rw [he, card_insert_of_notMem (by simp only [mem_Ico]; omega), Nat.card_Ico, if_pos hc]
    push_cast
    rfl
  · have he : supp i ∩ supp g = Ico (max (low i) j) i := by
      ext x; simp only [hsi, h.supp_gap, mem_inter, mem_insert, mem_Ico]; omega
    rw [he, Nat.card_Ico, if_neg hc, add_zero]

/-- The first vector of norm at least three, and which side of the gap is connected to it. -/
theorem exists_first : ∃ s, 2 ≤ s ∧ s ≤ k + 1 ∧ Big low s ∧ SmallBelow low s ∧
    ∀ x, 1 ≤ x → x ≤ g - 1 → JustRight.Reach low (g - 1) x 1 ∨ JustRight.Reach low (g - 1) x s := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  have hb := h.big_succ
  rcases h.below.exists_first_big with hall | ⟨s, hs2, hsn, hs, hbelow⟩
  · have := hall (k + 1) (by omega) (by omega)
    simp only [Big] at hb
    omega
  refine ⟨s, hs2, ?_, hs, hbelow, fun x hx hxg =>
    (h.below.reach_one_or_first hs hbelow x hx hxg).imp (·.mono hxg) (·.mono hxg)⟩
  by_contra hc
  have := hbelow (k + 1) (by omega) (by omega)
  simp only [Big] at hb
  omega

/-- A smaller neighbour of the gappy vector other than `k`, `k + 1` is adjacent to one of them. -/
theorem adj_side_of_adj_gap {i : ℕ} (hi : 1 ≤ i) (hig : i < g) (hik : i ≠ k) (hik' : i ≠ k + 1)
    (hadj : Adj supp i g) : JustRight.Adj low i k ∨ JustRight.Adj low i (k + 1) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  obtain ⟨e1, e2⟩ := adj_gap h.oneGap h.heavy_succ
  obtain ⟨s, -, -, -, -, hbase⟩ := h.exists_first
  have key : ∀ y, 1 ≤ y → y < g → i ≠ y → Adj supp g y → JustRight.Reach low (g - 1) i y →
      JustRight.Adj low i y := fun y hy hyg hne hgy hr =>
    (h.adj_iff_below hi hig hy hyg).1 (h.graph.adj_of_reach g i y hgn hi hig hy hyg hne
      hadj.symm hgy ((reach_iff_of_justRight h.eq_Ico_below le_rfl).2 hr))
  rcases hbase i hi (by omega) with a | a <;> rcases hbase k hk (by omega) with b | b <;>
    rcases hbase (k + 1) (by omega) (by omega) with c | c
  all_goals first
    | exact absurd (b.trans c.symm) h.not_reach
    | exact Or.inl (key k hk (by omega) hik e1 (a.trans b.symm))
    | exact Or.inr (key (k + 1) (by omega) (by omega) hik' e2 (a.trans c.symm))

/-- A vector of norm two below `g` next to two later vectors of norm at least three has only
vectors of norm two below it. -/
theorem small_of_two_heavy {q b₁ b₂ : ℕ} (hq : 1 ≤ q) (hqg : q < g) (hqs : low q + 1 = q)
    (hne : b₁ ≠ b₂) (hb₁ : q < b₁ ∧ b₁ ≤ n ∧ Heavy supp b₁ ∧ Adj supp q b₁)
    (hb₂ : q < b₂ ∧ b₂ ≤ n ∧ Heavy supp b₂ ∧ Adj supp q b₂) :
    ∀ x, 1 ≤ x → x ≤ q → low x + 1 = x := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  intro x hx hxq
  by_contra hxb
  classical
  have hex : ∃ d, d ≤ q ∧ low (q - d) + 1 ≠ q - d :=
    ⟨q - x, by omega, by rwa [show q - (q - x) = x by omega]⟩
  obtain ⟨hdq, hd⟩ := Nat.find_spec hex
  have hdx : Nat.find hex ≤ q - x :=
    Nat.find_le ⟨by omega, by rwa [show q - (q - x) = x by omega]⟩
  have hd0 : Nat.find hex ≠ 0 := fun e => hd (by rwa [e, Nat.sub_zero])
  have hsmall : ∀ y, q - Nat.find hex < y → y ≤ q → low y + 1 = y := fun y hy hyq => by
    by_contra hne'
    exact Nat.find_min hex (m := q - y) (by omega)
      ⟨by omega, by rwa [show q - (q - y) = y by omega]⟩
  have hbig : Big low (q - Nat.find hex) :=
    (h.below.small_or_big (by omega) (by omega)).resolve_left hd
  refine h.graph.no_heavy_run (q - Nat.find hex + 1) q (q - Nat.find hex) b₁ b₂ (by omega)
    (by omega) (by omega) (fun y hy hyq => ?_) (by omega) (by omega) hne
    ⟨by omega, by omega, (h.heavy_iff (by omega) (by omega) (by omega)).2 hbig,
      _, le_rfl, by omega, ?_⟩
    ⟨by omega, hb₁.2.1, hb₁.2.2.1, q, by omega, le_rfl, hb₁.2.2.2⟩
    ⟨by omega, hb₂.2.1, hb₂.2.2.1, q, by omega, le_rfl, hb₂.2.2.2⟩
  · rw [(h.eq_Ico_below y (by omega) (by omega)).2, Nat.card_Ico]
    have := hsmall y (by omega) hyq
    omega
  · refine (h.adj_iff_below (by omega) (by omega) (by omega) (by omega)).2 ?_
    have := hsmall (q - Nat.find hex + 1) (by omega) (by omega)
    exact (JustRight.adj_of_lt (by omega) (Or.inl (by omega))).symm

/-- If `v_k` has norm two and a neighbour of norm at least three besides `v_g`, all below it have
norm two. -/
theorem smallBelow_of_adj {i : ℕ} (hki : k + 1 < i) (hig : i < g) (hbi : Big low i)
    (hli : low i = k) (hk0 : low k + 1 = k) : SmallBelow low (k + 1) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  exact fun l hl hlk => h.small_of_two_heavy hk (by omega) hk0 (by omega : i ≠ g)
    ⟨by omega, by omega, (h.heavy_iff (by omega) (by omega) (by omega)).2 hbi,
      (h.adj_iff_below hk (by omega) (by omega) hig).2
        (JustRight.adj_of_lt (by omega) (Or.inl hli))⟩
    ⟨by omega, hgn, h.heavy_gap, (adj_gap h.oneGap h.heavy_succ).1.symm⟩ l hl (by omega)

/-- **The smaller neighbours of the gappy vector** are `k`, `k + 1`, possibly `k + 2` of norm two
with `j = k + 2`, and vectors supported from `k` when all below `k + 1` have norm two. -/
theorem neighbour_cases {i : ℕ} (hi : 1 ≤ i) (hig : i < g) (hadj : Adj supp i g) :
    i = k ∨ i = k + 1 ∨ (i = k + 2 ∧ j = k + 2 ∧ low i + 1 = i) ∨
      (k + 1 < i ∧ low i = k ∧ Big low i ∧ SmallBelow low (k + 1)) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  by_cases hik : i = k
  · exact Or.inl hik
  by_cases hik' : i = k + 1
  · exact Or.inr (Or.inl hik')
  refine Or.inr (Or.inr ?_)
  have hp := (adj_iff_of_lt hig).1 hadj
  rw [h.pairing_gap hi hig] at hp
  have hlt := (h.eq_Ico_below i hi (by omega)).1
  have hbk := h.big_succ
  simp only [Big] at hbk
  rcases h.adj_side_of_adj_gap hi hig hik hik' hadj with e | e
  · rcases Nat.lt_or_gt_of_ne hik with hlt' | hgt
    · split_ifs at hp <;> omega
    rcases h.below.small_or_big hi (by omega) with hs | hb
    · rcases e.symm.of_lt hgt with e' | ⟨e', e''⟩ <;> omega
    rcases h.below.small_or_big hk (by omega : k ≤ g - 1) with hks | hkb
    · rcases e.symm.of_lt hgt with e' | ⟨e', e''⟩
      · exact Or.inr ⟨by omega, e', hb, h.smallBelow_of_adj (by omega) hig hb e' hks⟩
      · omega
    · exact absurd ((h.adj_iff_below hk (by omega) hi hig).2 e.symm) fun e' =>
        h.graph.no_heavy_triangle g k i ⟨by omega, hgn⟩ ⟨hk, by omega⟩ ⟨hi, by omega⟩ h.heavy_gap
          ((h.heavy_iff hk (by omega) (by omega)).2 hkb)
          ((h.heavy_iff hi (by omega) (by omega)).2 hb)
          (adj_gap h.oneGap h.heavy_succ).1 hadj.symm e'
  · rcases h.below.small_or_big hi (by omega) with hs | hb
    · rcases Nat.lt_or_gt_of_ne hik' with hlt' | hgt
      · split_ifs at hp <;> omega
      · rcases e.symm.of_lt hgt with e' | ⟨e', e''⟩ <;> [skip; omega]
        refine Or.inl ⟨by omega, ?_, hs⟩
        split_ifs at hp <;> omega
    · exact absurd ((h.adj_iff_below (by omega) (by omega) hi hig).2 e.symm) fun e' =>
        h.graph.no_heavy_triangle g (k + 1) i ⟨by omega, hgn⟩ ⟨by omega, by omega⟩ ⟨hi, by omega⟩
          h.heavy_gap h.heavy_succ ((h.heavy_iff hi (by omega) (by omega)).2 hb)
          (adj_gap h.oneGap h.heavy_succ).2 hadj.symm e'

/-- A vector of norm at least three between `k + 1` and `j` is supported above `k`, or from `k`
with all below `k + 1` of norm two. -/
theorem low_of_big_lt {i : ℕ} (hki : k + 1 < i) (hij : i < j) (hb : Big low i) :
    k < low i ∨ (low i = k ∧ SmallBelow low (k + 1)) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  simp only [Big] at hb
  by_cases hlk : k < low i
  · exact Or.inl hlk
  have hadj : Adj supp i g := (adj_iff_of_lt (by omega)).2 (by
    rw [h.pairing_gap (by omega) (by omega)]
    split_ifs <;> omega)
  rcases h.neighbour_cases (by omega) (by omega) hadj with e | e | ⟨-, e, -⟩ | ⟨-, e, -, e'⟩
  · omega
  · omega
  · omega
  · exact Or.inr ⟨e, e'⟩

/-- The vector of index `j` is of norm two with `j = k + 2`, or is supported from at most `k`. -/
theorem low_gap_le : (j = k + 2 ∧ low j + 1 = j) ∨ (Big low j ∧ low j ≤ k) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  rcases h.below.small_or_big (by omega : 1 ≤ j) (by omega) with hs | hb
  · have hadj : Adj supp j g := (adj_iff_of_lt hjg).2 (by
      rw [h.pairing_gap (by omega) hjg]
      split_ifs <;> omega)
    rcases h.neighbour_cases (by omega) hjg hadj with e | e | ⟨-, e, -⟩ | ⟨-, -, e, -⟩
    · omega
    · omega
    · exact Or.inl ⟨e, hs⟩
    · simp only [Big] at e; omega
  · refine Or.inr ⟨hb, ?_⟩
    simp only [Big] at hb
    by_contra hc
    have hadj : Adj supp j g := (adj_iff_of_lt hjg).2 (by
      rw [h.pairing_gap (by omega) hjg]
      split_ifs <;> omega)
    rcases h.neighbour_cases (by omega) hjg hadj with e | e | ⟨-, -, e⟩ | ⟨-, e, -, -⟩ <;> omega

/-- Between `j` and `g` only the vector of index `j + 1` can have norm at least three. -/
theorem big_above_cases {i : ℕ} (hji : j < i) (hig : i < g) (hb : Big low i) :
    i = j + 1 ∧ ((low i = k ∧ SmallBelow low (k + 1)) ∨ (k < low i ∧ low i < j)) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  have hp := h.pairing_gap (i := i) (by omega) hig
  have hle := h.graph.pairing_le i g (by omega) hig hgn
    ((h.heavy_iff (by omega) (by omega) (by omega)).2 hb) h.heavy_gap
  simp only [Big] at hb
  by_cases h0 : pairing supp i g = 0
  · rw [hp] at h0
    split_ifs at h0 <;> omega
  rcases h.neighbour_cases (by omega) hig ((adj_iff_of_lt hig).2 h0) with
    e | e | ⟨-, -, e⟩ | ⟨-, e, -, e'⟩
  · omega
  · omega
  · omega
  · refine ⟨?_, Or.inl ⟨e, e'⟩⟩
    rw [hp] at hle
    split_ifs at hle <;> omega

end IsGapped

end Greene.Gappy
