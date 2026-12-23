/-
The intersection graph of unbreakable standard vectors, given by the supports below the diagonal.
-/
import Canon.Lemmas.Greene.JustRightGraph
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Pairing graphs of supports

A standard basis without tight vectors is given by the supports `supp j ⊆ [0, j)`: the vector of
index `j` is `-e_j + ∑_{i ∈ supp j} e_i`.  Two of them pair to `Gappy.pairing`.  When the lattice
they span is a sum of linear lattices the graph of non-zero pairings is the intersection graph of
intervals, and `Gappy.IsUnbreakableGraph` collects the facts about it that Section 7 of Greene's
paper on the lens space realisation problem uses.  A segment without gappy vectors has an
intersection graph in the sense of `JustRight.IsIntersectionGraph`.

## Main definitions

* `Greene.Gappy.pairing`, `Heavy`, `Adj`, `Reach`.
* `Greene.Gappy.IsUnbreakableGraph`: the properties of the graph.

## Main statements

* `Greene.Gappy.pairing_Ico`: the pairing of just right vectors.
* `Greene.Gappy.IsUnbreakableGraph.isIntersectionGraph`: the graph of a just right segment.
-/

namespace Greene.Gappy

open Finset

variable (supp : ℕ → Finset ℕ)

/-- The pairing of the vectors of index `i < j`. -/
def pairing (i j : ℕ) : ℤ := ((supp i ∩ supp j).card : ℤ) - if i ∈ supp j then 1 else 0

/-- The vector of index `j` has norm at least three. -/
def Heavy (j : ℕ) : Prop := 2 ≤ (supp j).card

/-- The vector of index `j` pairs non-trivially with that of the smaller index `i`. -/
def AdjLt (i j : ℕ) : Prop := i < j ∧ pairing supp i j ≠ 0

/-- Two vectors pair non-trivially. -/
def Adj (i j : ℕ) : Prop := AdjLt supp i j ∨ AdjLt supp j i

/-- Adjacency inside the indices `1, …, m`. -/
def AdjWithin (m i j : ℕ) : Prop := 1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ m ∧ Adj supp i j

/-- Connection inside the indices `1, …, m`. -/
def Reach (m i j : ℕ) : Prop := Relation.ReflTransGen (AdjWithin supp m) i j

variable {supp}

/-- Adjacency is symmetric. -/
theorem Adj.symm {i j : ℕ} (h : Adj supp i j) : Adj supp j i := h.elim Or.inr Or.inl

/-- Adjacency with a larger index is non-zero pairing. -/
theorem adj_iff_of_lt {i j : ℕ} (hij : i < j) : Adj supp i j ↔ pairing supp i j ≠ 0 := by
  refine ⟨fun h => ?_, fun h => Or.inl ⟨hij, h⟩⟩
  rcases h with h | h
  · exact h.2
  · exact absurd h.1 (by omega)

/-- No vector is adjacent to itself. -/
theorem Adj.ne {i j : ℕ} (h : Adj supp i j) : i ≠ j := by
  rintro rfl
  rcases h with h | h <;> exact lt_irrefl _ h.1

/-- Connection is symmetric. -/
theorem Reach.symm {m i j : ℕ} (h : Reach supp m i j) : Reach supp m j i := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩ ih

/-- Connection is transitive. -/
theorem Reach.trans {m i j l : ℕ} (h : Reach supp m i j) (h' : Reach supp m j l) :
    Reach supp m i l :=
  Relation.ReflTransGen.trans h h'

/-- Connection grows with the segment. -/
theorem Reach.mono {m m' i j : ℕ} (hm : m ≤ m') (h : Reach supp m i j) :
    Reach supp m' i j := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    exact .tail ih ⟨h.1, h.2.1.trans hm, h.2.2.1, h.2.2.2.1.trans hm, h.2.2.2.2⟩

/-- Adjacent indices of a segment are connected in it. -/
theorem Reach.of_adj {m i j : ℕ} (h : Adj supp i j) (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j)
    (hjm : j ≤ m) : Reach supp m i j :=
  .single ⟨hi, him, hj, hjm, h⟩

/-- The pairing of two just right vectors. -/
theorem pairing_Ico {i j a b : ℕ} (hi : supp i = Ico a i) (hj : supp j = Ico b j) (hij : i < j) :
    pairing supp i j = ((i - max a b : ℕ) : ℤ) - if b ≤ i then 1 else 0 := by
  rw [pairing, hi, hj, Ico_inter_Ico, Nat.card_Ico, min_eq_left hij.le]
  simp only [mem_Ico, hij, and_true]

/-- The norm of a just right vector. -/
theorem heavy_iff_of_eq_Ico {j a : ℕ} (hj : supp j = Ico a j) : Heavy supp j ↔ a + 2 ≤ j := by
  rw [Heavy, hj, Nat.card_Ico]
  omega

/-- The properties of the pairing graph of a standard basis without tight vectors of a sum of
linear lattices: supports lie below the index and contain its predecessor, the index after a gap
has norm at least three, two vectors of norm at least three pair to at most one, the graph has no
claw, no triangle of three vectors of norm at least three, no run of vectors of norm two next to
three vectors of norm at least three, and two neighbours of the largest index of a segment that
are connected below it are adjacent. -/
structure IsUnbreakableGraph (supp : ℕ → Finset ℕ) (n : ℕ) : Prop where
  /-- The support of a vector lies below its index. -/
  lt_of_mem : ∀ j, 1 ≤ j → j ≤ n → ∀ i ∈ supp j, i < j
  /-- The support of a vector contains the preceding index. -/
  pred_mem : ∀ j, 1 ≤ j → j ≤ n → j - 1 ∈ supp j
  /-- The vector after a gap has norm at least three. -/
  heavy_of_gap : ∀ j i, j ≤ n → i ∈ supp j → i + 1 < j → i + 1 ∉ supp j → Heavy supp (i + 1)
  /-- Vectors of norm at least three pair to at most one. -/
  pairing_le : ∀ i j, 1 ≤ i → i < j → j ≤ n → Heavy supp i → Heavy supp j → pairing supp i j ≤ 1
  /-- There is no claw. -/
  no_claw : ∀ c a b d, (1 ≤ c ∧ c ≤ n) → (1 ≤ a ∧ a ≤ n) → (1 ≤ b ∧ b ≤ n) → (1 ≤ d ∧ d ≤ n) →
    a ≠ b → a ≠ d → b ≠ d → Adj supp c a → Adj supp c b → Adj supp c d →
    Adj supp a b ∨ Adj supp a d ∨ Adj supp b d
  /-- There is no heavy triangle. -/
  no_heavy_triangle : ∀ a b c, (1 ≤ a ∧ a ≤ n) → (1 ≤ b ∧ b ≤ n) → (1 ≤ c ∧ c ≤ n) →
    Heavy supp a → Heavy supp b → Heavy supp c → Adj supp a b → Adj supp a c → Adj supp b c → False
  /-- No run of vectors of norm two is next to three vectors of norm at least three. -/
  no_heavy_run : ∀ p q b₁ b₂ b₃, 1 ≤ p → p ≤ q → q ≤ n →
    (∀ x, p ≤ x → x ≤ q → (supp x).card = 1) → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
    (1 ≤ b₁ ∧ b₁ ≤ n ∧ Heavy supp b₁ ∧ ∃ x, p ≤ x ∧ x ≤ q ∧ Adj supp x b₁) →
    (1 ≤ b₂ ∧ b₂ ≤ n ∧ Heavy supp b₂ ∧ ∃ x, p ≤ x ∧ x ≤ q ∧ Adj supp x b₂) →
    (1 ≤ b₃ ∧ b₃ ≤ n ∧ Heavy supp b₃ ∧ ∃ x, p ≤ x ∧ x ≤ q ∧ Adj supp x b₃) → False
  /-- Connected neighbours of the top of a segment are adjacent. -/
  adj_of_reach : ∀ m a b, m ≤ n → 1 ≤ a → a < m → 1 ≤ b → b < m → a ≠ b →
    Adj supp m a → Adj supp m b → Reach supp (m - 1) a b → Adj supp a b

namespace IsUnbreakableGraph

variable {n m : ℕ} {low : ℕ → ℕ}

/-- A vector is of norm two, with support the preceding index, or of norm at least three. -/
theorem small_or_heavy (h : IsUnbreakableGraph supp n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    supp j = {j - 1} ∨ Heavy supp j := by
  have hm := h.pred_mem j hj hjn
  by_cases hh : Heavy supp j
  · exact Or.inr hh
  · refine Or.inl (eq_singleton_iff_unique_mem.2 ⟨hm, fun x hx => ?_⟩)
    exact card_le_one.1 (by rw [Heavy] at hh; omega) x hx _ hm

/-- The vector of index `1` is `e₀ - e₁`. -/
theorem supp_one (h : IsUnbreakableGraph supp n) (hn : 1 ≤ n) : supp 1 = {0} :=
  eq_singleton_iff_unique_mem.2 ⟨h.pred_mem 1 le_rfl hn,
    fun x hx => by have := h.lt_of_mem 1 le_rfl hn x hx; omega⟩

/-- A segment of just right vectors has adjacency given by the first support indices. -/
theorem adj_iff_of_justRight (hs : ∀ i, 1 ≤ i → i ≤ m → low i < i ∧ supp i = Ico (low i) i)
    {i j : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    Adj supp i j ↔ JustRight.Adj low i j := by
  have key : ∀ a b, 1 ≤ a → a < b → b ≤ m →
      (AdjLt supp a b ↔ JustRight.AdjLt low a b) := by
    intro a b ha hab hb
    obtain ⟨hla, hsa⟩ := hs a ha (by omega)
    obtain ⟨hlb, hsb⟩ := hs b (by omega) hb
    rw [AdjLt, pairing_Ico hsa hsb hab, JustRight.AdjLt]
    split_ifs <;> omega
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · have := key i j hi hlt hjm
    exact or_congr this ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩
  · exact ⟨fun e => absurd rfl e.ne, fun e => e.elim (fun e => absurd e.1 (by omega))
      fun e => absurd e.1 (by omega)⟩
  · have := key j i hj hgt him
    exact or_congr ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩ this

/-- Connection inside a just right segment. -/
theorem reach_iff_of_justRight (hs : ∀ i, 1 ≤ i → i ≤ m → low i < i ∧ supp i = Ico (low i) i)
    {l i j : ℕ} (hl : l ≤ m) : Reach supp l i j ↔ JustRight.Reach low l i j := by
  constructor <;> intro hr
  · induction hr with
    | refl => exact .refl
    | tail _ e ih =>
      exact .tail ih ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1,
        (adj_iff_of_justRight hs e.1 (e.2.1.trans hl) e.2.2.1 (e.2.2.2.1.trans hl)).1 e.2.2.2.2⟩
  · induction hr with
    | refl => exact .refl
    | tail _ e ih =>
      exact .tail ih ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1,
        (adj_iff_of_justRight hs e.1 (e.2.1.trans hl) e.2.2.1 (e.2.2.2.1.trans hl)).2 e.2.2.2.2⟩

/-- **The graph of a just right segment is an intersection graph.** -/
theorem isIntersectionGraph (h : IsUnbreakableGraph supp n) (hmn : m ≤ n)
    (hs : ∀ i, 1 ≤ i → i ≤ m → low i < i ∧ supp i = Ico (low i) i) :
    JustRight.IsIntersectionGraph low m where
  low_lt i hi him := (hs i hi him).1
  pairing i j hi hij hjm h1 h2 := by
    obtain ⟨hli, hsi⟩ := hs i hi (by omega)
    obtain ⟨hlj, hsj⟩ := hs j (by omega) hjm
    have := h.pairing_le i j hi hij (by omega) ((heavy_iff_of_eq_Ico hsi).2 h2)
      ((heavy_iff_of_eq_Ico hsj).2 (by omega))
    rw [pairing_Ico hsi hsj hij, if_pos (by omega)] at this
    omega
  no_claw c a b d hc ha hb hd hab had hbd h1 h2 h3 := by
    have := h.no_claw c a b d ⟨hc.1, by omega⟩ ⟨ha.1, by omega⟩ ⟨hb.1, by omega⟩
      ⟨hd.1, by omega⟩ hab had hbd ((adj_iff_of_justRight hs hc.1 hc.2 ha.1 ha.2).2 h1)
      ((adj_iff_of_justRight hs hc.1 hc.2 hb.1 hb.2).2 h2)
      ((adj_iff_of_justRight hs hc.1 hc.2 hd.1 hd.2).2 h3)
    rwa [adj_iff_of_justRight hs ha.1 ha.2 hb.1 hb.2, adj_iff_of_justRight hs ha.1 ha.2 hd.1 hd.2,
      adj_iff_of_justRight hs hb.1 hb.2 hd.1 hd.2] at this
  no_heavy_triangle a b c ha hab hbc hcm h1 h2 h3 e1 e2 e3 :=
    h.no_heavy_triangle a b c ⟨ha, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ((heavy_iff_of_eq_Ico (hs a ha (by omega)).2).2 h1)
      ((heavy_iff_of_eq_Ico (hs b (by omega) (by omega)).2).2 h2)
      ((heavy_iff_of_eq_Ico (hs c (by omega) hcm).2).2 h3)
      ((adj_iff_of_justRight hs ha (by omega) (by omega) (by omega)).2 e1)
      ((adj_iff_of_justRight hs ha (by omega) (by omega) hcm).2 e2)
      ((adj_iff_of_justRight hs (by omega) (by omega) (by omega) hcm).2 e3)
  no_heavy_run p q b₁ b₂ b₃ hp hpq hqm hrun h12 h13 h23 k₁ k₂ k₃ := by
    have conv : ∀ b, (b ≤ m ∧ JustRight.Big low b ∧
        ∃ x, p ≤ x ∧ x ≤ q ∧ JustRight.Adj low x b) →
        1 ≤ b ∧ b ≤ n ∧ Heavy supp b ∧ ∃ x, p ≤ x ∧ x ≤ q ∧ Adj supp x b := by
      rintro b ⟨hb, hbig, x, hpx, hxq, hxb⟩
      have hb1 : 1 ≤ b := by simp only [JustRight.Big] at hbig; omega
      exact ⟨hb1, by omega, (heavy_iff_of_eq_Ico (hs b hb1 hb).2).2 hbig, x, hpx, hxq,
        (adj_iff_of_justRight hs (by omega) (by omega) hb1 hb).2 hxb⟩
    refine h.no_heavy_run p q b₁ b₂ b₃ hp hpq (by omega) (fun x hx hxq => ?_) h12 h13 h23
      (conv b₁ k₁) (conv b₂ k₂) (conv b₃ k₃)
    have := hrun x hx hxq
    rw [(hs x (by omega) (by omega)).2, Nat.card_Ico]
    omega
  adj_of_reach l a b hlm ha hal hb hbl hab h1 h2 hr :=
    (adj_iff_of_justRight hs ha (by omega) hb (by omega)).1 (h.adj_of_reach l a b (by omega) ha hal
      hb hbl hab ((adj_iff_of_justRight hs (by omega) hlm ha (by omega)).2 h1)
      ((adj_iff_of_justRight hs (by omega) hlm hb (by omega)).2 h2)
      ((reach_iff_of_justRight hs (by omega)).2 hr))

end IsUnbreakableGraph

end Greene.Gappy
