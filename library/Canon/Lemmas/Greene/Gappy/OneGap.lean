/-
A standard basis without tight vectors has at most one gappy vector.
-/
import Canon.Lemmas.Greene.Gappy.Graph
import Canon.Lemmas.Greene.Gappy.Shapes
import Mathlib.Data.Finset.Max

/-!
# The unique gappy vector

Lemma 7.1 of Greene's paper on the lens space realisation problem: without tight vectors there is
at most one gappy vector, its support is `{k} ∪ [j, g)`, and the indices `k` and `k + 1` are not
connected below `g`.

## Main definitions

* `Greene.Gappy.IsGappyAt`: the vector of an index is gappy.
* `Greene.Gappy.firstSupport`: the least index of a support.

## Main statements

* `Greene.Gappy.IsUnbreakableGraph.exists_hasOneGap`: Lemma 7.1.
* `Greene.Gappy.IsUnbreakableGraph.reach_all`: from `g` on the graph is connected.
-/

namespace Greene.Gappy

open Finset

variable (supp : ℕ → Finset ℕ)

/-- The vector of index `j` is gappy. -/
def IsGappyAt (j : ℕ) : Prop := ∃ i ∈ supp j, i + 1 < j ∧ i + 1 ∉ supp j

/-- The least index of a support, `0` for an empty one. -/
def firstSupport (j : ℕ) : ℕ := if h : (supp j).Nonempty then (supp j).min' h else 0

variable {supp}

/-- Without gaps below `q` a support contains everything between a member and `q`. -/
theorem mem_of_no_gap {j x q : ℕ} (hx : x ∈ supp j) (_hxq : x ≤ q)
    (hgap : ∀ y, x ≤ y → y < q → y ∈ supp j → y + 1 ∈ supp j) :
    ∀ y, x ≤ y → y ≤ q → y ∈ supp j := by
  intro y
  induction y with
  | zero => intro hy _; rwa [show x = 0 by omega] at hx
  | succ y ih =>
    intro hy hyq
    rcases Nat.eq_or_lt_of_le hy with e | e
    · exact e ▸ hx
    · exact hgap y (by omega) (by omega) (ih (by omega) (by omega))

namespace IsUnbreakableGraph

variable {n : ℕ} (h : IsUnbreakableGraph supp n)
include h

/-- A vector that is not gappy is just right. -/
theorem eq_Ico_of_not_gappy {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hg : ¬ IsGappyAt supp j) :
    firstSupport supp j < j ∧ supp j = Ico (firstSupport supp j) j := by
  have hp := h.pred_mem j hj hjn
  rw [firstSupport, dif_pos ⟨_, hp⟩]
  set a := (supp j).min' ⟨_, hp⟩ with ha
  have ham : a ∈ supp j := min'_mem _ _
  have haj := h.lt_of_mem j hj hjn a ham
  refine ⟨haj, ext fun y => ⟨fun hy => mem_Ico.2 ⟨min'_le _ _ hy, h.lt_of_mem j hj hjn y hy⟩,
    fun hy => ?_⟩⟩
  rw [mem_Ico] at hy
  refine mem_of_no_gap ham (q := j - 1) (by omega) (fun z _ hz hzm => ?_) y hy.1 (by omega)
  by_contra hne
  exact hg ⟨z, hzm, by omega, hne⟩

/-- A just right vector of norm at least three contains the two preceding indices. -/
theorem mem_of_heavy_of_not_gappy {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hg : ¬ IsGappyAt supp j)
    (hh : Heavy supp j) : 2 ≤ j ∧ j - 1 ∈ supp j ∧ j - 2 ∈ supp j := by
  obtain ⟨hlt, he⟩ := h.eq_Ico_of_not_gappy hj hjn hg
  rw [Heavy, he, Nat.card_Ico] at hh
  rw [he]
  simp only [mem_Ico]
  omega

/-- The vectors before the gappy one form an intersection graph, with first support indices
`low`. -/
theorem isIntersectionGraph_below {low : ℕ → ℕ} {g k j m : ℕ}
    (hG : HasOneGap supp low g k j m) (hmn : m ≤ n) :
    JustRight.IsIntersectionGraph low (g - 1) :=
  h.isIntersectionGraph (by have := hG.1; omega) fun i hi hig =>
    hG.2.2.2.2.2 i hi (by have := hG.1; omega) (by omega)

omit h in
/-- The gappy index is adjacent to `k` and to `k + 1`. -/
theorem adj_gap {g k j m : ℕ} {low : ℕ → ℕ} (hG : HasOneGap supp low g k j m)
    (hk : Heavy supp (k + 1)) : Adj supp g k ∧ Adj supp g (k + 1) := by
  obtain ⟨hgn, hk1, hkj, hjg, hsg, hlow⟩ := hG
  obtain ⟨hlk, hsk⟩ := hlow k hk1 (by omega) (by omega)
  obtain ⟨hlk', hsk'⟩ := hlow (k + 1) (by omega) (by omega) (by omega)
  rw [heavy_iff_of_eq_Ico hsk'] at hk
  constructor
  · refine ((adj_iff_of_lt (by omega)).2 ?_).symm
    rw [pairing, hsg, hsk, disjoint_iff_inter_eq_empty.1 ?_, card_empty,
      if_pos (mem_insert_self _ _)]
    · omega
    · simp only [disjoint_left, mem_insert, mem_Ico]
      omega
  · refine ((adj_iff_of_lt (by omega)).2 ?_).symm
    have hi : supp (k + 1) ∩ supp g = {k} := by
      ext x
      simp only [hsg, hsk', mem_inter, mem_insert, mem_Ico, mem_singleton]
      omega
    rw [pairing, hi, card_singleton, if_neg]
    · omega
    · simp only [hsg, mem_insert, mem_Ico]
      omega

/-- **From the gappy index on the graph is connected**: every index of `1, …, m` is connected to
`1` inside the segment, when all vectors of the segment but the gappy one are just right. -/
theorem reach_all {low : ℕ → ℕ} {g k j m : ℕ} (hG : HasOneGap supp low g k j m) (hmn : m ≤ n)
    (hk : Heavy supp (k + 1)) (hsep : ¬ Reach supp (g - 1) k (k + 1)) {i : ℕ} (hi : 1 ≤ i)
    (him : i ≤ m) : Reach supp m i 1 := by
  obtain ⟨e1, e2⟩ := adj_gap hG hk
  have hI := h.isIntersectionGraph_below hG hmn
  obtain ⟨hgm, hk1, hkj, hjg, hsg, hlow⟩ := hG
  have hs : ∀ x, 1 ≤ x → x ≤ g - 1 → low x < x ∧ supp x = Ico (low x) x := fun x hx hxg =>
    hlow x hx (by omega) (by omega)
  rcases hI.exists_first_big with hall | ⟨s, hs2, hsg', hsbig, hbelow⟩
  · exfalso
    have := hall (k + 1) (by omega) (by omega)
    rw [heavy_iff_of_eq_Ico (hs (k + 1) (by omega) (by omega)).2] at hk
    omega
  have hbase : ∀ x, 1 ≤ x → x ≤ g - 1 → Reach supp (g - 1) x 1 ∨ Reach supp (g - 1) x s :=
    fun x hx hxg => (hI.reach_one_or_first hsbig hbelow x hx hxg).imp
      (fun e => (reach_iff_of_justRight hs le_rfl).2 (e.mono hxg))
      (fun e => (reach_iff_of_justRight hs le_rfl).2 (e.mono hxg))
  have hkk : Reach supp m k (k + 1) :=
    (Reach.of_adj e1.symm hk1 (by omega) (by omega) hgm).trans
      (Reach.of_adj e2 (by omega) hgm (by omega) (by omega))
  have hm : g - 1 ≤ m := by omega
  have h1s : Reach supp m 1 s := by
    rcases hbase k hk1 (by omega) with a | a <;>
      rcases hbase (k + 1) (by omega) (by omega) with b | b
    · exact absurd (a.trans b.symm) hsep
    · exact ((a.mono hm).symm.trans hkk).trans (b.mono hm)
    · exact ((b.mono hm).symm.trans hkk.symm).trans (a.mono hm)
    · exact absurd (a.trans b.symm) hsep
  have hlow' : ∀ x, 1 ≤ x → x < g → Reach supp m x 1 := fun x hx hxg =>
    (hbase x hx (by omega)).elim (·.mono hm) fun a => (a.mono hm).trans h1s.symm
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_trichotomy i g with hlt | rfl | hgt
    · exact hlow' i hi hlt
    · exact (Reach.of_adj e1 (by omega) him hk1 (by omega)).trans (hlow' k hk1 (by omega))
    obtain ⟨hli, hsi⟩ := hlow i hi him (by omega)
    by_cases h0 : low i = 0
    · simp only [JustRight.Big] at hsbig
      refine (Reach.of_adj ((adj_iff_of_lt (by omega : s < i)).2 ?_).symm hi him (by omega)
        (by omega)).trans h1s.symm
      rw [pairing_Ico (hs s (by omega) hsg').2 hsi (by omega), if_pos (by omega)]
      omega
    · have hli' : low i ≤ m := by omega
      refine (Reach.of_adj ?_ hi him (by omega) hli').trans (ih _ hli (by omega) hli')
      refine ((adj_iff_of_lt hli).2 ?_).symm
      have hnot : ∀ x ∈ supp (low i), x < low i :=
        fun x hx => h.lt_of_mem _ (by omega) (by omega) x hx
      rw [pairing, hsi, disjoint_iff_inter_eq_empty.1 ?_, card_empty,
        if_pos (mem_Ico.2 ⟨le_rfl, hli⟩)]
      · omega
      · simp only [disjoint_left, mem_Ico]
        exact fun x hx hx' => absurd (hnot x hx) (by omega)

/-- The first gappy vector: `{k} ∪ [j, g)`, with `v_{k+1}` of norm at least three and `k`, `k + 1`
not connected below `g`. -/
theorem exists_first_gap (hex : ∃ j, j ≤ n ∧ IsGappyAt supp j) :
    ∃ g k j, HasOneGap supp (firstSupport supp) g k j g ∧ g ≤ n ∧ Heavy supp (k + 1) ∧
      ¬ Reach supp (g - 1) k (k + 1) := by
  classical
  obtain ⟨g, ⟨hgn, hg⟩, hgmin⟩ :
      ∃ g, (g ≤ n ∧ IsGappyAt supp g) ∧ ∀ x, x < g → ¬ (x ≤ n ∧ IsGappyAt supp x) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun x => Nat.find_min hex⟩
  have hgap : ∃ i, i ∈ supp g ∧ i + 1 < g ∧ i + 1 ∉ supp g := hg
  obtain ⟨k, ⟨hkm, hkg, hk1⟩, hkmin⟩ :
      ∃ k, (k ∈ supp g ∧ k + 1 < g ∧ k + 1 ∉ supp g) ∧
        ∀ x, x < k → ¬ (x ∈ supp g ∧ x + 1 < g ∧ x + 1 ∉ supp g) :=
    ⟨Nat.find hgap, Nat.find_spec hgap, fun x => Nat.find_min hgap⟩
  have hjr : ∀ x, 1 ≤ x → x < g →
      firstSupport supp x < x ∧ supp x = Ico (firstSupport supp x) x := fun x hx hxg =>
    h.eq_Ico_of_not_gappy hx (by omega) fun e => hgmin x hxg ⟨by omega, e⟩
  have hjr' : ∀ x, 1 ≤ x → x < g → ¬ IsGappyAt supp x := fun x _ hxg e =>
    hgmin x hxg ⟨by omega, e⟩
  have hHk : Heavy supp (k + 1) := h.heavy_of_gap g k hgn hkm hkg hk1
  obtain ⟨hk2, -, hkk⟩ := h.mem_of_heavy_of_not_gappy (by omega) (by omega)
    (hjr' (k + 1) (by omega) hkg) hHk
  obtain ⟨hla, hsa⟩ := hjr (k + 1) (by omega) hkg
  set a := firstSupport supp (k + 1) with ha
  rw [hsa, mem_Ico] at hkk
  have hHg : Heavy supp g := by
    refine one_lt_card.2 ⟨k, hkm, g - 1, h.pred_mem g (by omega) hgn, ?_⟩
    omega
  have hle := h.pairing_le (k + 1) g (by omega) hkg hgn hHk hHg
  rw [pairing, if_neg hk1, sub_zero] at hle
  have hint : supp (k + 1) ∩ supp g = {k} := by
    refine (eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨?_, hkm⟩, fun x hx =>
      card_le_one.1 (by omega) x hx k (mem_inter.2 ⟨?_, hkm⟩)⟩)
    all_goals rw [hsa, mem_Ico]; omega
  -- `k` is the least member
  have hmin : ∀ x ∈ supp g, k ≤ x := by
    intro x hx
    by_contra hlt
    have hmem : k - 1 ∈ supp g := mem_of_no_gap hx (q := k) (by omega) (fun y hxy hyk hy => by
      by_contra hne
      exact hkmin y hyk ⟨hy, by omega, hne⟩) (k - 1) (by omega) (by omega)
    have : k - 1 ∈ supp (k + 1) ∩ supp g :=
      mem_inter.2 ⟨by rw [hsa, mem_Ico]; omega, hmem⟩
    rw [hint, mem_singleton] at this
    omega
  have hadjk : Adj supp g k := by
    refine ((adj_iff_of_lt (by omega)).2 ?_).symm
    rw [pairing, disjoint_iff_inter_eq_empty.1 ?_, card_empty, if_pos hkm]
    · omega
    · exact disjoint_left.2 fun x hx hx' => by
        have := h.lt_of_mem k (by omega) (by omega) x hx
        have := hmin x hx'
        omega
  have hadjk' : Adj supp g (k + 1) := by
    refine ((adj_iff_of_lt hkg).2 ?_).symm
    rw [pairing, hint, card_singleton, if_neg hk1]
    omega
  have hnadj : ¬ Adj supp k (k + 1) := fun hadj => by
    rcases h.small_or_heavy (j := k) (by omega) (by omega) with hsm | hhk
    · rw [adj_iff_of_lt (by omega), pairing, hsm, singleton_inter_of_mem (by
        rw [hsa, mem_Ico]; omega), card_singleton, if_pos (by rw [hsa, mem_Ico]; omega)] at hadj
      omega
    · exact h.no_heavy_triangle g k (k + 1) ⟨by omega, hgn⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ hHg hhk hHk hadjk hadjk' hadj
  have hsep : ¬ Reach supp (g - 1) k (k + 1) := fun hr =>
    hnadj (h.adj_of_reach g k (k + 1) hgn (by omega) (by omega) (by omega) hkg (by omega) hadjk
      hadjk' hr)
  -- no second gap
  have huniq : ∀ l ∈ supp g, l + 1 < g → l + 1 ∉ supp g → l = k := by
    intro l hl hlg hl1
    rcases Nat.eq_or_lt_of_le (hmin l hl) with e | hkl
    · exact e.symm
    exfalso
    have hHl := h.heavy_of_gap g l hgn hl hlg hl1
    obtain ⟨-, -, hll⟩ := h.mem_of_heavy_of_not_gappy (by omega) (by omega)
      (hjr' (l + 1) (by omega) hlg) hHl
    obtain ⟨hlb, hsb⟩ := hjr (l + 1) (by omega) hlg
    set b := firstSupport supp (l + 1) with hb
    rw [hsb, mem_Ico] at hll
    have hle := h.pairing_le (l + 1) g (by omega) hlg hgn hHl hHg
    rw [pairing, if_neg hl1, sub_zero] at hle
    have hkb : k < b := by
      by_contra hc
      have := card_le_one.1 (by omega : (supp (l + 1) ∩ supp g).card ≤ 1) k
        (mem_inter.2 ⟨by rw [hsb, mem_Ico]; omega, hkm⟩) l
        (mem_inter.2 ⟨by rw [hsb, mem_Ico]; omega, hl⟩)
      omega
    have hgl : Adj supp g (l + 1) := by
      refine ((adj_iff_of_lt hlg).2 ?_).symm
      have : 0 < (supp (l + 1) ∩ supp g).card :=
        card_pos.2 ⟨l, mem_inter.2 ⟨by rw [hsb, mem_Ico]; omega, hl⟩⟩
      rw [pairing, if_neg hl1]
      omega
    have hkl' : ¬ Adj supp k (l + 1) := fun hadj => by
      rw [adj_iff_of_lt (by omega), pairing, if_neg (by rw [hsb, mem_Ico]; omega),
        disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun x hx hx' => by
          have := h.lt_of_mem k (by omega) (by omega) x hx
          rw [hsb, mem_Ico] at hx'
          omega), card_empty] at hadj
      omega
    have hk'l : ¬ Adj supp (k + 1) (l + 1) := fun hadj =>
      h.no_heavy_triangle g (k + 1) (l + 1) ⟨by omega, hgn⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ hHg hHk hHl hadjk' hgl hadj
    rcases h.no_claw g k (k + 1) (l + 1) ⟨by omega, hgn⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) hadjk hadjk' hgl with e | e | e
    exacts [hnadj e, hkl' e, hk'l e]
  have hexj : ∃ x, x ∈ supp g ∧ k < x := ⟨g - 1, h.pred_mem g (by omega) hgn, by omega⟩
  obtain ⟨j, ⟨hjm, hkj⟩, hjmin⟩ :
      ∃ j, (j ∈ supp g ∧ k < j) ∧ ∀ x, x < j → ¬ (x ∈ supp g ∧ k < x) :=
    ⟨Nat.find hexj, Nat.find_spec hexj, fun x => Nat.find_min hexj⟩
  have hjg := h.lt_of_mem g (by omega) hgn j hjm
  have hkj' : k + 1 < j := by
    by_contra hc
    exact hk1 (by rwa [show k + 1 = j by omega])
  refine ⟨g, k, j, ⟨le_rfl, by omega, hkj', hjg, ext fun x => ?_,
    fun x hx hxg hne => hjr x hx (by omega)⟩, hgn, hHk, hsep⟩
  simp only [mem_insert, mem_Ico]
  constructor
  · intro hx
    have := h.lt_of_mem g (by omega) hgn x hx
    rcases Nat.eq_or_lt_of_le (hmin x hx) with e | hlt
    · exact Or.inl e.symm
    · exact Or.inr ⟨by by_contra hc; exact hjmin x (by omega) ⟨hx, hlt⟩, this⟩
  · rintro (rfl | ⟨hjx, hxg⟩)
    · exact hkm
    refine mem_of_no_gap hjm (q := g - 1) (by omega) (fun y hjy hyg hy => ?_) x hjx (by omega)
    by_contra hne
    have := huniq y hy (by omega) hne
    omega

/-- **Greene, Lemma 7.1.** A standard basis with a gappy and no tight vector has exactly one gappy
vector; its support is `{k} ∪ [j, g)`, and `k` and `k + 1` are not connected below `g`. -/
theorem exists_hasOneGap (hex : ∃ j, j ≤ n ∧ IsGappyAt supp j) :
    ∃ g k j, HasOneGap supp (firstSupport supp) g k j n ∧ Heavy supp (k + 1) ∧
      ¬ Reach supp (g - 1) k (k + 1) := by
  classical
  obtain ⟨g, k, j, hG, hgn, hHk, hsep⟩ := h.exists_first_gap hex
  have hg1 := hG.2.1
  have hkj := hG.2.2.1
  have hjg := hG.2.2.2.1
  have hsg := hG.2.2.2.2.1
  by_cases hsec : ∃ x, g < x ∧ x ≤ n ∧ IsGappyAt supp x
  swap
  · refine ⟨g, k, j, ⟨hgn, hg1, hkj, hjg, hsg, fun x hx hxn hne => ?_⟩, hHk, hsep⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hG.2.2.2.2.2 x hx (by omega) hne
    · exact h.eq_Ico_of_not_gappy hx hxn fun e => hsec ⟨x, hgt, hxn, e⟩
  exfalso
  obtain ⟨f, ⟨hgf, hfn, hf⟩, hfmin⟩ :
      ∃ f, (g < f ∧ f ≤ n ∧ IsGappyAt supp f) ∧
        ∀ x, x < f → ¬ (g < x ∧ x ≤ n ∧ IsGappyAt supp x) :=
    ⟨Nat.find hsec, Nat.find_spec hsec, fun x => Nat.find_min hsec⟩
  have hGf : HasOneGap supp (firstSupport supp) g k j (f - 1) :=
    ⟨by omega, hg1, hkj, hjg, hsg, fun x hx hxf hne => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hG.2.2.2.2.2 x hx (by omega) hne
      · exact h.eq_Ico_of_not_gappy hx (by omega) fun e =>
          hfmin x (by omega) ⟨hgt, by omega, e⟩⟩
  have hconn : ∀ a b, 1 ≤ a → a < f → 1 ≤ b → b < f → Reach supp (f - 1) a b :=
    fun a b ha haf hb hbf => (h.reach_all hGf (by omega) hHk hsep ha (by omega)).trans
      (h.reach_all hGf (by omega) hHk hsep hb (by omega)).symm
  have hgap : ∃ i, i ∈ supp f ∧ i + 1 < f ∧ i + 1 ∉ supp f := hf
  obtain ⟨p, ⟨hpm, hpf, hp1⟩, hpmin⟩ :
      ∃ p, (p ∈ supp f ∧ p + 1 < f ∧ p + 1 ∉ supp f) ∧
        ∀ x, x < p → ¬ (x ∈ supp f ∧ x + 1 < f ∧ x + 1 ∉ supp f) :=
    ⟨Nat.find hgap, Nat.find_spec hgap, fun x => Nat.find_min hgap⟩
  have hHp := h.heavy_of_gap f p hfn hpm hpf hp1
  have hHf : Heavy supp f :=
    one_lt_card.2 ⟨p, hpm, f - 1, h.pred_mem f (by omega) hfn, by omega⟩
  have hle := h.pairing_le (p + 1) f (by omega) hpf hfn hHp hHf
  rw [pairing, if_neg hp1, sub_zero] at hle
  have hpp : p ∈ supp (p + 1) := h.pred_mem (p + 1) (by omega) (by omega)
  have hone : ∀ x ∈ supp (p + 1), x ∈ supp f → x = p := fun x hx hx' =>
    card_le_one.1 (by omega) x (mem_inter.2 ⟨hx, hx'⟩) p (mem_inter.2 ⟨hpp, hpm⟩)
  have hadjp : Adj supp f (p + 1) := by
    refine ((adj_iff_of_lt hpf).2 ?_).symm
    have : 0 < (supp (p + 1) ∩ supp f).card := card_pos.2 ⟨p, mem_inter.2 ⟨hpp, hpm⟩⟩
    rw [pairing, if_neg hp1]
    omega
  -- the least member `l` of the support is adjacent to `v_f`
  obtain ⟨l, hlm, hlmin⟩ : ∃ l, l ∈ supp f ∧ ∀ x, x < l → x ∉ supp f :=
    ⟨Nat.find (p := fun l => l ∈ supp f) ⟨p, hpm⟩, Nat.find_spec (p := fun l => l ∈ supp f) _,
      fun x => Nat.find_min (p := fun l => l ∈ supp f) _⟩
  have hlp : l ≤ p := not_lt.1 fun e => hlmin p e hpm
  have hrun : ∀ y, l ≤ y → y ≤ p → y ∈ supp f := mem_of_no_gap hlm hlp fun y _ hyp hy => by
    by_contra hne
    exact hpmin y hyp ⟨hy, by omega, hne⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · -- the support of `v_{p + 1}` has a second member below `p`
    obtain ⟨x, hx, hxp⟩ := exists_mem_ne hHp p
    have := h.lt_of_mem (p + 1) (by omega) (by omega) x hx
    exact hxp (hone x hx (hrun x (by omega) (by omega)))
  have hadjl : Adj supp f l := by
    refine ((adj_iff_of_lt (by omega)).2 ?_).symm
    rw [pairing, disjoint_iff_inter_eq_empty.1 ?_, card_empty, if_pos hlm]
    · omega
    · exact disjoint_left.2 fun x hx hx' =>
        hlmin x (h.lt_of_mem l hl0 (by omega) x hx) hx'
  have hlp' : Adj supp l (p + 1) := h.adj_of_reach f l (p + 1) hfn hl0 (by omega) (by omega) hpf
    (by omega) hadjl hadjp (hconn l (p + 1) hl0 (by omega) (by omega) hpf)
  rcases h.small_or_heavy hl0 (by omega : l ≤ n) with hls | hlh
  swap
  · exact h.no_heavy_triangle f l (p + 1) ⟨by omega, hfn⟩ ⟨hl0, by omega⟩ ⟨by omega, by omega⟩
      hHf hlh hHp hadjl hadjp hlp'
  have hlne : l ≠ g := fun e => by
    have hk : k ∈ supp l := by rw [e, hsg]; exact mem_insert_self _ _
    rw [hls, mem_singleton] at hk
    omega
  rw [adj_iff_of_lt (by omega), pairing, hls] at hlp'
  by_cases hl1 : l - 1 ∈ supp (p + 1) <;> by_cases hl2 : l ∈ supp (p + 1)
  · rw [singleton_inter_of_mem hl1, card_singleton, if_pos hl2] at hlp'
    omega
  · -- a gap of `v_{p + 1}` at `l - 1` would need a vector of norm three at `l`
    have := h.heavy_of_gap (p + 1) (l - 1) (by omega) hl1 (by omega)
      (by rwa [show l - 1 + 1 = l by omega])
    rw [show l - 1 + 1 = l by omega, Heavy, hls, card_singleton] at this
    omega
  swap
  · rw [singleton_inter_of_notMem hl1, card_empty, if_neg hl2] at hlp'
    omega
  have hlp_eq : l = p := hone l hl2 hlm
  subst hlp_eq
  -- the vector after the gap is `v_g`, and `j = g - 1`
  have hlg : l + 1 = g := by
    by_contra hne
    obtain ⟨hlt, he⟩ := hGf.2.2.2.2.2 (l + 1) (by omega) (by omega) hne
    rw [heavy_iff_of_eq_Ico he] at hHp
    rw [he, mem_Ico] at hl1
    omega
  rw [hlg, hsg, mem_insert, mem_Ico] at hl1
  have hjl : j = l := by omega
  subst hjl
  rw [hlg] at hadjp
  have hjone : supp j = {j - 1} := hls
  have hgj : Adj supp g j := by
    refine ((adj_iff_of_lt (by omega)).2 ?_).symm
    rw [pairing, hjone, hsg, disjoint_iff_inter_eq_empty.1 ?_, card_empty,
      if_pos (by simp only [mem_insert, mem_Ico]; omega)]
    · omega
    · simp only [disjoint_left, mem_singleton, mem_insert, mem_Ico]
      omega
  -- `v_j` is adjacent to `v_k` or `v_{k+1}` below `g`
  have hj1 : Adj supp j (k + 1) := by
    obtain ⟨e1, e2⟩ := adj_gap hG hHk
    have hsb : ∀ x, 1 ≤ x → x ≤ g - 1 →
        firstSupport supp x < x ∧ supp x = Ico (firstSupport supp x) x :=
      fun x hx hxg => hG.2.2.2.2.2 x hx (by omega) (by omega)
    have hI := h.isIntersectionGraph_below hG hgn
    rcases hI.exists_first_big with hall | ⟨s, -, -, hs, hb⟩
    · have := hall (k + 1) (by omega) (by omega)
      rw [heavy_iff_of_eq_Ico (hsb (k + 1) (by omega) (by omega)).2] at hHk
      omega
    have hbase : ∀ x, 1 ≤ x → x ≤ g - 1 →
        Reach supp (g - 1) x 1 ∨ Reach supp (g - 1) x s := fun x hx hxg =>
      (hI.reach_one_or_first hs hb x hx hxg).imp
        (fun e => (reach_iff_of_justRight hsb le_rfl).2 (e.mono hxg))
        (fun e => (reach_iff_of_justRight hsb le_rfl).2 (e.mono hxg))
    have hkadj : ∀ y, (y = k ∨ y = k + 1) → Adj supp g y → Reach supp (g - 1) j y →
        Adj supp j y := fun y hy hgy hr =>
      h.adj_of_reach g j y hgn (by omega) (by omega) (by omega) (by omega) (by omega) hgj hgy hr
    have hjk : ¬ Adj supp j k := fun e => by
      have e' := e.symm
      rw [adj_iff_of_lt (by omega), pairing, hjone,
        disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun x hx hx' => by
          have := h.lt_of_mem k (by omega) (by omega) x hx
          rw [mem_singleton] at hx'
          omega), card_empty, if_neg (by rw [mem_singleton]; omega)] at e'
      omega
    rcases hbase j (by omega) (by omega) with a | a <;>
      rcases hbase k (by omega) (by omega) with b | b <;>
      rcases hbase (k + 1) (by omega) (by omega) with c | c
    all_goals first
      | exact absurd (b.trans c.symm) hsep
      | exact absurd (hkadj k (Or.inl rfl) e1 (a.trans b.symm)) hjk
      | exact hkadj (k + 1) (Or.inr rfl) e2 (a.trans c.symm)
  have hHg : Heavy supp g := by rw [← hlg]; exact hHp
  refine h.no_heavy_run j j (k + 1) g f (by omega) le_rfl (by omega)
    (fun x hx hx' => by rw [show x = j by omega, hjone, card_singleton]) (by omega) (by omega)
    (by omega) ⟨by omega, by omega, hHk, j, le_rfl, le_rfl, hj1⟩
    ⟨by omega, hgn, hHg, j, le_rfl, le_rfl, hgj.symm⟩
    ⟨by omega, hfn, hHf, j, le_rfl, le_rfl, hadjl.symm⟩

end IsUnbreakableGraph

end Greene.Gappy
