/-
The vectors after a tight one that stay outside its interval.
-/
import Canon.Lemmas.Greene.Tight.Graph
import Canon.Lemmas.Greene.Tight.Shapes

/-!
# A segment outside the tight interval

Proposition 8.5 of Greene's paper on the lens space realisation problem: if the vectors below the
tight index `t` have norm two and no interval of index at most `m` has a vertex of norm at least
three inside the tight one, the vectors of index at most `m` are just right and grow beyond `t` by
the steps `Tight.IsTightExpansion`.

## Main definitions

* `Greene.Tight.IsSegment`: the conclusion, for the first support indices.

## Main statements

* `Greene.Tight.IsTightGraph.isSegment`: Proposition 8.5.
* `Greene.Tight.IsTightGraph.chain_tight`: the segment is connected to `t`.
-/

namespace Greene.Tight

open Finset Gappy JustRight

variable {supp : ℕ → Finset ℕ} {t n : ℕ} {Adj : ℕ → ℕ → Prop} {In : ℕ → Prop}

/-- The vectors of index at most `m` other than `t` are just right, of norm two below `t` and
expansions above. -/
def IsSegment (supp : ℕ → Finset ℕ) (t m : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ m → i ≠ t →
    firstSupport supp i < i ∧ supp i = Ico (firstSupport supp i) i ∧
      (i < t → firstSupport supp i + 1 = i) ∧
      (t < i → IsTightExpansion (firstSupport supp) t i)

/-- The first index of a support that is an interval. -/
theorem firstSupport_eq {j a : ℕ} (h : supp j = Ico a j) (ha : a < j) :
    firstSupport supp j = a := by
  have hm : a ∈ supp j := h.symm ▸ mem_Ico.2 ⟨le_rfl, ha⟩
  rw [firstSupport, dif_pos ⟨a, hm⟩]
  exact le_antisymm (min'_le _ _ hm) (le_min' _ _ _ fun x hx => by
    rw [h, mem_Ico] at hx
    exact hx.1)

namespace IsTightGraph

variable (G : IsTightGraph supp t n Adj In)
include G

/-- Two just right vectors pair by the first indices of their supports. -/
theorem adj_iff_Ico {i j a b : ℕ} (hi : Other t n i) (hj : Other t n j) (hij : i < j)
    (ha : supp i = Ico a i) (hb : supp j = Ico b j) :
    (Adj i j ↔ ((i - max a b : ℕ) : ℤ) - (if b ≤ i then 1 else 0) ≠ 0) ∧
      |((i - max a b : ℕ) : ℤ) - (if b ≤ i then 1 else 0)| ≤ 1 := by
  have := G.adj_iff i j hi hj hij.ne
  rwa [pair_of_lt hi.2.2 hj.2.2 hij, pairing_Ico ha hb hij] at this

/-- The tight vector and a just right one outside its interval. -/
theorem adj_tight_Ico {j a : ℕ} (hj : Other t n j) (hI : ¬ In j) (h : supp j = Ico a j)
    (ha : a < j) :
    (Adj t j ↔ ((min j t - a : ℕ) : ℤ) + (if a = 0 then 1 else 0) -
        (if j < t ∨ a ≤ t ∧ t < j then 1 else 0) ≠ 0) ∧
      |((min j t - a : ℕ) : ℤ) + (if a = 0 then 1 else 0) -
        (if j < t ∨ a ≤ t ∧ t < j then 1 else 0)| ≤ 1 := by
  have := G.adj_tight j hj hI
  rwa [tightPairing_Ico h ha] at this

/-- **Greene, Lemma 8.4.** With norm two below `t`, a vector with a vertex inside the tight
interval has index at least `t + 2` and support `[0, t) ∪ {j - 1}`, sharing an end with the tight
interval, or `{t - 1, j - 1}`, crossing it. -/
theorem inside_cases (hsmall : ∀ x, 1 ≤ x → x < t → supp x = {x - 1}) {j : ℕ} (hI : In j) :
    t + 2 ≤ j ∧ ((supp j = insert (j - 1) (range t) ∧ Adj t j) ∨
      (2 ≤ t ∧ supp j = {t - 1, j - 1} ∧ ¬ Adj t j)) := by
  obtain ⟨hjo, hh, hrel⟩ := G.of_inside j hI
  have ht1 := G.one_le
  have hn := G.le
  obtain ⟨hj1, hjn, hjt⟩ := hjo
  have hgt : t < j := by
    by_contra hle
    exact G.not_inside_of_small (hsmall j hj1 (by omega)) hI
  have hp := G.pred_mem j ⟨hj1, hjn, hjt⟩
  have hlt := G.lt_of_mem j ⟨hj1, hjn, hjt⟩
  obtain ⟨-, hmin, -⟩ := G.eq_Ico_or_gap ⟨hj1, hjn, hjt⟩
  set l := firstSupport supp j with hl
  have hlm : l ∈ supp j := by
    rw [hl, firstSupport, dif_pos ⟨_, hp⟩]
    exact min'_mem _ _
  -- the part below `t` is `[l, t)`
  have hB : supp j ∩ range t = Ico l t := by
    ext x
    simp only [mem_inter, mem_range, mem_Ico]
    exact ⟨fun hx => ⟨hmin x hx.1, hx.2⟩, fun hx => ⟨G.Ico_subset ⟨hj1, hjn, hjt⟩ hlm hgt.le
      (fun y hy hyt => ⟨by omega, hsmall y (by omega) hyt⟩) (mem_Ico.2 hx), hx.2⟩⟩
  have h0 : 0 ∈ supp j ↔ l = 0 :=
    ⟨fun h => by have := hmin 0 h; omega, fun e => e ▸ hlm⟩
  have hsd := card_inter_add_card_sdiff (supp j) (range t)
  rw [hB, Nat.card_Ico] at hsd
  have hpC : j - 1 ∈ supp j \ range t := mem_sdiff.2 ⟨hp, by simp only [mem_range]; omega⟩
  have hC : 1 ≤ (supp j \ range t).card := card_pos.2 ⟨_, hpC⟩
  rw [tightPairing, hB, Nat.card_Ico, if_congr h0 rfl rfl] at hrel
  have hsucc : j ≠ t + 1 := by
    intro e
    subst e
    simp only [Nat.add_sub_cancel] at hp
    have hC1 : (supp (t + 1) \ range t).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      rw [mem_sdiff, mem_range] at hx hy
      have := hlt x hx.1
      have := hlt y hy.1
      omega
    by_cases hl0 : l = 0
    · refine (G.not_inside_succ hjn (Subset.antisymm (fun x hx => mem_range.2 (hlt x hx))
        fun x hx => ?_)).2 hI
      rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 hx) with hxt | rfl
      · have : x ∈ Ico l t := mem_Ico.2 ⟨by omega, hxt⟩
        rw [← hB, mem_inter] at this
        exact this.1
      · exact hp
    · rw [if_pos (Or.inr hp), if_neg hl0] at hrel
      omega
  refine ⟨by omega, ?_⟩
  by_cases hti : t ∈ supp j
  · exfalso
    rw [if_pos (Or.inr hti)] at hrel
    have htC : t ∈ supp j \ range t := mem_sdiff.2 ⟨hti, by simp⟩
    have h2 : ({t, j - 1} : Finset ℕ) ⊆ supp j \ range t :=
      insert_subset htC (singleton_subset_iff.2 hpC)
    have h2' := card_le_card h2
    rw [card_pair (by omega)] at h2'
    have hcard : (supp j).card = 2 := by
      rcases hrel with ⟨-, e⟩ | ⟨-, e | ⟨e, -⟩⟩ <;> [skip; skip; exact e] <;>
        split_ifs at e <;> omega
    refine G.not_inside_pred_add j hjn (by omega) (eq_of_subset_of_card_le (fun x hx =>
      (mem_sdiff.1 (h2 hx)).1) ?_).symm hI
    rw [card_pair (by omega)]
    omega
  rw [if_neg (not_or.2 ⟨hgt.not_gt, hti⟩), sub_zero] at hrel
  -- the part above is `{j - 1}`
  have hone : (supp j \ range t).card = 1 →
      supp j = insert (j - 1) (Ico l t) := fun h1 => by
    obtain ⟨c, hc⟩ := card_eq_one.1 h1
    rw [hc, mem_singleton] at hpC
    ext x
    rw [mem_insert, ← hB, mem_inter, mem_range]
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun e => e ▸ hp) And.left⟩
    by_cases hxt : x < t
    · exact Or.inr ⟨hx, hxt⟩
    · have : x ∈ supp j \ range t := mem_sdiff.2 ⟨hx, by simp only [mem_range]; omega⟩
      rw [hc, mem_singleton] at this
      exact Or.inl (this.trans hpC.symm)
  rcases hrel with ⟨hadj, e⟩ | ⟨hna, e | ⟨hc, e⟩⟩
  · -- an end piece
    have hl0 : l = 0 := by
      by_contra hl0
      rw [if_neg hl0] at e
      omega
    rw [if_pos hl0] at e
    refine Or.inl ⟨?_, hadj⟩
    rw [hone (by omega), hl0, range_eq_Ico]
  swap
  · split_ifs at e <;> omega
  by_cases hl0 : l = 0
  · exfalso
    rw [if_pos hl0] at e
    obtain ⟨m, hm, hmi⟩ := exists_mem_ne (s := supp j \ range t) (by omega) (j - 1)
    have hm' := mem_sdiff.1 hm
    rw [mem_range] at hm'
    have := hlt m hm'.1
    refine G.not_inside_three j m hjn (Nat.lt_of_le_of_ne (by omega) fun e' => hti (e' ▸ hm'.1))
      (by omega) ?_ hI
    have h2 : ({m, j - 1} : Finset ℕ) = supp j \ range t :=
      eq_of_subset_of_card_le (insert_subset hm (singleton_subset_iff.2 hpC))
        (by rw [card_pair hmi]; omega)
    have h3 : supp j = (supp j \ range t) ∪ (supp j ∩ range t) := (sdiff_union_inter _ _).symm
    rw [h3, hB, ← h2, hl0, ← range_eq_Ico]
    simp [insert_union, singleton_union]
  rw [if_neg hl0] at e
  have hl1 : l < t := by
    by_contra hle
    rw [Heavy] at hh
    omega
  have hone' := hone (by omega)
  refine Or.inr ⟨by omega, ?_, hna⟩
  -- `l = t - 1`, by a claw at `v_l`
  rcases (by omega : l = t - 1 ∨ l + 1 < t) with hlt1 | hlt1
  · rw [hone', hlt1, show Ico (t - 1) t = {t - 1} by ext x; simp; omega]
    exact Finset.pair_comm _ _
  exfalso
  have hsl := hsmall l (by omega) hl1
  have hsl1 := hsmall (l + 1) (by omega) hlt1
  have ol : Other t n l := ⟨by omega, by omega, by omega⟩
  have ol1 : Other t n (l + 1) := ⟨by omega, by omega, by omega⟩
  have oj : Other t n j := ⟨hj1, hjn, hjt⟩
  have mem : ∀ x, x ∈ supp j ↔ x = j - 1 ∨ (l ≤ x ∧ x < t) := fun x => by rw [hone']; simp
  have pj : ∀ x, 1 ≤ x → x < t → pairing supp x j =
      (if l + 1 ≤ x then 1 else 0) - (if l ≤ x then 1 else 0) := fun x h1 h2 => by
    rw [pairing, hsmall x h1 h2, if_congr ((mem x).trans (by omega : _ ↔ l ≤ x)) rfl rfl]
    congr 1
    by_cases hx : l + 1 ≤ x
    · rw [if_pos hx, inter_eq_left.2 (singleton_subset_iff.2 ((mem _).2 (Or.inr ⟨by omega,
        by omega⟩))), card_singleton]
      rfl
    · rw [if_neg hx, disjoint_iff_inter_eq_empty.1 (disjoint_singleton_left.2 fun e => by
        have := (mem _).1 e; omega), card_empty]
      rfl
  have a1 : Adj l (l + 1) := (G.adj_iff l (l + 1) ol ol1 (by omega)).1.2 (by
    rw [pair_of_lt ol.2.2 ol1.2.2 (lt_add_one l), pairing, hsl, hsl1,
      disjoint_iff_inter_eq_empty.1 (by simp; omega), card_empty, if_pos (by simp)]
    decide)
  have a2 : Adj l j := (G.adj_iff l j ol oj (by omega)).1.2 (by
    rw [pair_of_lt ol.2.2 hjt (by omega), pj l (by omega) hl1]
    split_ifs <;> omega)
  have n2 : ¬ Adj (l + 1) j := fun h => (G.adj_iff (l + 1) j ol1 oj (by omega)).1.1 h (by
    rw [pair_of_lt ol1.2.2 hjt (by omega), pj (l + 1) (by omega) hlt1]
    split_ifs <;> omega)
  by_cases hl' : l = 1
  · have a3 : Adj l t := G.symm _ _ ((G.adj_tight l ol (G.not_inside_of_small hsl)).1.2 (by
      rw [tightPairing_of_lt hsl (by omega) hl1, if_pos hl']
      omega))
    rcases G.no_claw l (l + 1) j t (by omega) (by omega) hjt a1 a2 a3 with h | h | h
    · exact n2 h
    · exact (G.adj_tight (l + 1) ol1 (G.not_inside_of_small hsl1)).1.1 (G.symm _ _ h) (by
        rw [tightPairing_of_lt hsl1 (by omega) hlt1, if_neg (by omega)])
    · exact hna (G.symm _ _ h)
  · have hsp := hsmall (l - 1) (by omega) (by omega)
    have op : Other t n (l - 1) := ⟨by omega, by omega, by omega⟩
    have a3 : Adj l (l - 1) := G.symm _ _ ((G.adj_iff (l - 1) l op ol (by omega)).1.2 (by
      rw [pair_of_lt op.2.2 ol.2.2 (by omega), pairing, hsl, hsp,
        disjoint_iff_inter_eq_empty.1 (by simp; omega), card_empty, if_pos (by simp)]
      decide))
    rcases G.no_claw l (l + 1) j (l - 1) (by omega) (by omega) (by omega) a1 a2 a3 with h | h | h
    · exact n2 h
    · exact (G.adj_iff (l - 1) (l + 1) op ol1 (by omega)).1.1 (G.symm _ _ h) (by
        rw [pair_of_lt op.2.2 ol1.2.2 (by omega), pairing, hsl1, hsp,
          disjoint_iff_inter_eq_empty.1 (by simp; omega), card_empty, if_neg (by simp; omega)]
        decide)
    · exact (G.adj_iff (l - 1) j op oj (by omega)).1.1 (G.symm _ _ h) (by
        rw [pair_of_lt op.2.2 hjt (by omega), pj (l - 1) (by omega) (by omega)]
        split_ifs <;> omega)

/-- A vector is adjacent to the positive first index of its support, if that is `t` only outside
the tight interval. -/
theorem adj_first {i a : ℕ} (hio : Other t n i) (ha : 1 ≤ a) (ham : a ∈ supp i)
    (hmin : ∀ x ∈ supp i, a ≤ x) (hI : a = t → ¬ In i) : Adj a i := by
  have hlt := G.lt_of_mem i hio a ham
  have hin := hio.2.1
  by_cases hat : a = t
  · subst hat
    refine (G.adj_tight i hio (hI rfl)).1.2 ?_
    have h0 : supp i ∩ range a = ∅ := by
      ext x
      simp only [mem_inter, mem_range, notMem_empty, iff_false, not_and]
      intro hx
      have := hmin x hx
      omega
    rw [tightPairing, h0, if_neg (fun h => by have := hmin 0 h; omega), if_pos (Or.inr ham),
      card_empty]
    decide
  · have hao : Other t n a := ⟨ha, by omega, hat⟩
    refine (G.adj_iff a i hao hio hlt.ne).1.2 ?_
    have h0 : supp a ∩ supp i = ∅ := by
      ext x
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hx hxi
      have := G.lt_of_mem a hao x hx
      have := hmin x hxi
      omega
    rw [pair_of_lt hat hio.2.2 hlt, pairing, h0, if_pos ham, card_empty]
    decide

/-- **Every index is connected to the tight one through indices not above it**, if the vectors
below `t` up to it have norm two. -/
theorem chain_max :
    ∀ i, 1 ≤ i → i ≤ n → (∀ x, 1 ≤ x → x < t → x ≤ i → supp x = {x - 1}) →
      Chain Adj (fun x => x ≤ i ∨ x = t) i t := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hin hsmall
    by_cases hit : i = t
    · exact hit ▸ .refl
    have hio : Other t n i := ⟨hi, hin, hit⟩
    have ht1 := G.one_le
    have hins : In i → t + 2 ≤ i ∧ ((supp i = insert (i - 1) (range t) ∧ Adj t i) ∨
        (2 ≤ t ∧ supp i = {t - 1, i - 1} ∧ ¬ Adj t i)) := fun hI => by
      refine G.inside_cases (fun x h1 h2 => hsmall x h1 h2 ?_) hI
      by_contra hxi
      exact G.not_inside_of_small (hsmall i hi (by omega) le_rfl) hI
    obtain ⟨hlt, hmin, -⟩ := G.eq_Ico_or_gap hio
    set a := firstSupport supp i with ha
    have ham : a ∈ supp i := by
      rw [ha, firstSupport, dif_pos ⟨_, G.pred_mem i hio⟩]
      exact min'_mem _ _
    by_cases ha0 : a = 0
    · refine .single (G.symm _ _ ?_) (Or.inl le_rfl) (Or.inr rfl)
      by_cases hI : In i
      · rcases (hins hI).2 with ⟨-, e⟩ | ⟨h2, e, -⟩
        · exact e
        · rw [e, mem_insert, mem_singleton] at ham
          have := (hins hI).1
          omega
      refine (G.adj_tight i hio hI).1.2 ?_
      rcases Nat.lt_or_gt_of_ne hit with hlti | hgti
      · have hs := hsmall i hi hlti le_rfl
        rw [hs, mem_singleton] at ham
        rw [tightPairing_of_lt hs hi hlti, if_pos (by omega)]
        omega
      have hsub : range t ⊆ supp i ∩ range t := fun x hx => mem_inter.2
        ⟨G.Ico_subset hio (ha0 ▸ ham) hgti.le (fun y hy hyt => ⟨by omega,
          hsmall y (by omega) hyt (by omega)⟩) (mem_Ico.2 ⟨Nat.zero_le x, mem_range.1 hx⟩), hx⟩
      have hle := card_le_card hsub
      rw [card_range] at hle
      rw [tightPairing, if_pos (ha0 ▸ ham)]
      split_ifs <;> omega
    have hadj : Adj i a := by
      refine G.symm _ _ (G.adj_first hio (by omega) ham hmin fun hat hI => ?_)
      rcases (hins hI).2 with ⟨e, -⟩ | ⟨-, e, -⟩
      · have := hmin 0 (e ▸ mem_insert_of_mem (mem_range.2 (by omega)))
        omega
      · have := hmin (t - 1) (e ▸ mem_insert_self _ _)
        omega
    exact (Chain.single (P := fun x => x ≤ i ∨ x = t) hadj (Or.inl le_rfl) (Or.inl hlt.le)).trans
      ((ih a hlt (by omega) (by omega) fun x h1 h2 h3 => hsmall x h1 h2 (by omega)).mono
        fun x hx => by omega)

/-- The vectors of a segment are connected to the tight one outside its interval. -/
theorem chain_tight {m : ℕ} (hm : IsSegment supp t m) (hmn : m ≤ n)
    (hI : ∀ i, i ≤ m → ¬ In i) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    Chain Adj (fun x => x ≤ max i t ∧ ¬ In x) i t := by
  have hsmall : ∀ x, 1 ≤ x → x < t → x ≤ m → supp x = {x - 1} := fun x h1 h2 h3 => by
    obtain ⟨-, e, e', -⟩ := hm x h1 h3 (by omega)
    have := e' h2
    rw [e]
    ext y
    simp only [mem_Ico, mem_singleton]
    omega
  refine (G.chain_max i hi (by omega) fun x h1 h2 h3 => hsmall x h1 h2 (by omega)).mono
    fun x hx => ⟨by omega, fun hIx => ?_⟩
  exact hI x (by have := (G.of_inside x hIx).1.2.2; omega) hIx

/-- An index of a segment is reached from any other avoiding a larger one. -/
theorem chain_segment {m : ℕ} (hm : IsSegment supp t m) (hmn : m ≤ n) (htm : t ≤ m)
    (hI : ∀ i, i ≤ m → ¬ In i) {i j : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    Chain Adj (fun x => x ≤ m ∧ ¬ In x) i j :=
  ((G.chain_tight hm hmn hI hi him).mono fun _ hx => ⟨hx.1.trans (by omega), hx.2⟩).trans
    (G.chain_symm ((G.chain_tight hm hmn hI hj hjm).mono
      fun _ hx => ⟨hx.1.trans (by omega), hx.2⟩))

/-- Above the first support index of a vector after a segment come only vectors of norm two. -/
theorem small_above_low {j l : ℕ} (hm : IsSegment supp t (j - 1)) (htj : t < j) (hjn : j ≤ n)
    (hI : ∀ i, i ≤ j → ¬ In i) (hl : l < j) (hsj : supp j = Ico l j) {i : ℕ} (hli : l + 1 < i)
    (hij : i < j) : i ≠ t ∧ firstSupport supp i + 1 = i := by
  by_contra hc
  have hio : 1 ≤ i := by omega
  have hjo : Other t n j := ⟨by omega, hjn, by omega⟩
  have hjbig : Heavy supp j := (heavy_iff_of_eq_Ico hsj).2 (by omega)
  have htl : 1 ≤ t := G.one_le
  have hseg := fun x (h : x ≤ j - 1) => hI x (by omega)
  -- `i` is adjacent to `j`, with pairing one
  have hib : i = t ∨ Heavy supp i := by
    by_cases hit : i = t
    · exact Or.inl hit
    · obtain ⟨hlt, hsi, -, -⟩ := hm i hio (by omega) hit
      exact Or.inr ((heavy_iff_of_eq_Ico hsi).2 (by omega))
  obtain ⟨hji, hpi⟩ : Adj j i ∧ pair supp t j i = 1 := by
    by_cases hit : i = t
    · subst hit
      obtain ⟨h1, h2⟩ := G.adj_tight_Ico hjo (hI j le_rfl) hsj hl
      rw [abs_le] at h2
      refine ⟨G.symm _ _ (h1.2 ?_), ?_⟩
      · split_ifs at h2 ⊢ <;> omega
      · rw [pair_comm (by omega), pair_self_left, tightPairing_Ico hsj hl]
        split_ifs at h2 ⊢ <;> omega
    · obtain ⟨hlt, hsi, -, -⟩ := hm i hio (by omega) hit
      have hio' : Other t n i := ⟨hio, by omega, hit⟩
      obtain ⟨h1, h2⟩ := G.adj_iff_Ico hio' hjo hij hsi hsj
      rw [if_pos (by omega : l ≤ i), abs_le] at h2
      refine ⟨G.symm _ _ (h1.2 ?_), ?_⟩
      · rw [if_pos (by omega : l ≤ i)]
        omega
      · rw [pair_comm (by omega), pair_of_lt hit hjo.2.2 hij, pairing_Ico hsi hsj hij,
          if_pos (by omega : l ≤ i)]
        omega
  -- and `j` is adjacent to `t` or to a smaller index connected to it
  by_cases hit : i = t
  · -- then `v_l` and `v_t` pair negatively
    rw [hit] at hji hpi hli hij
    obtain ⟨-, h2⟩ := G.adj_tight_Ico hjo (hI j le_rfl) hsj hl
    rw [abs_le] at h2
    have hl1 : 1 ≤ l := by split_ifs at h2 <;> omega
    obtain ⟨hll, hsl, hsml, -⟩ := hm l hl1 (by omega) (by omega)
    have hlo : Other t n l := ⟨hl1, by omega, by omega⟩
    have hjl : Adj j l := G.symm _ _ ((G.adj_iff_Ico hlo hjo hl hsl hsj).1.2 (by
      rw [if_pos le_rfl]; omega))
    have hpl : pair supp t j l = -1 := by
      rw [pair_comm (by omega), pair_of_lt hlo.2.2 hjo.2.2 hl, pairing_Ico hsl hsj hl,
        if_pos le_rfl]
      omega
    obtain ⟨-, hpos⟩ := G.pair_pos_of_chain hjl hji (by omega)
      ((G.chain_segment hm (by omega) (by omega) hseg hl1 (by omega) G.one_le (by omega)).mono
        fun x hx => show x ≠ j by omega)
    rw [hpl, pair_comm (i := t) (j := j) (by omega), hpi] at hpos
    have hlt := hsml (by omega)
    rw [pair_comm (by omega), pair_self_left, tightPairing_Ico hsl hll] at hpos
    split_ifs at hpos <;> omega
  · -- then `t`, `i` and `j` are a heavy triple
    obtain ⟨hlt, hsi, hsmi, -⟩ := hm i hio (by omega) hit
    have hti : t < i := by
      by_contra hle
      have := hsmi (by omega)
      exact hc ⟨hit, this⟩
    have htj' : Chain Adj (fun x => ¬ In x ∧ x ≠ i) t j := by
      by_cases hl0 : l = 0
      · refine .single ((G.adj_tight_Ico hjo (hI j le_rfl) hsj hl).1.2 ?_)
          ⟨G.not_inside_self, Ne.symm hit⟩ ⟨hI j le_rfl, hij.ne'⟩
        obtain ⟨-, h2⟩ := G.adj_tight_Ico hjo (hI j le_rfl) hsj hl
        rw [abs_le] at h2
        split_ifs at h2 ⊢ <;> omega
      · refine (G.chain_symm ((G.chain_tight hm (by omega) hseg (i := l) (by omega) (by omega)).mono
          fun x hx => ⟨hx.2, show x ≠ i by omega⟩)).trans (.single ?_ ⟨hI l (by omega), by omega⟩
          ⟨hI j le_rfl, hij.ne'⟩)
        by_cases hlt' : l = t
        · refine hlt' ▸ (G.adj_tight_Ico hjo (hI j le_rfl) hsj hl).1.2 ?_
          split_ifs <;> omega
        · obtain ⟨hll, hsl, -, -⟩ := hm l (by omega) (by omega) hlt'
          refine (G.adj_iff_Ico ⟨by omega, by omega, hlt'⟩ hjo hl hsl hsj).1.2 ?_
          rw [if_pos le_rfl]
          omega
    exact G.no_triple (fun x => ¬ In x) (Or.inr fun _ hx => hx) t i j (Ne.symm hit) (by omega)
      hij.ne G.not_inside_self (hI i (by omega)) (hI j le_rfl) (Or.inl rfl) hib (Or.inr hjbig)
      ((G.chain_segment hm (by omega) (by omega) hseg G.one_le (by omega) hio (by omega)).mono
        fun x hx => ⟨hx.2, show x ≠ j by omega⟩) htj'
      (.single (G.symm _ _ hji) ⟨hI i (by omega), hit⟩ ⟨hI j le_rfl, by omega⟩)

/-- A vector after a segment is just right. -/
theorem eq_Ico_of_segment {j : ℕ} (hm : IsSegment supp t (j - 1)) (htj : t < j) (hjn : j ≤ n)
    (hI : ∀ i, i ≤ j → ¬ In i) :
    firstSupport supp j < j ∧ supp j = Ico (firstSupport supp j) j := by
  have hjo : Other t n j := ⟨by omega, hjn, by omega⟩
  obtain ⟨hlj, hmin, he | ⟨k, hlk, hkj, hmem, hgap, hnext⟩⟩ := G.eq_Ico_or_gap hjo
  · exact ⟨hlj, he⟩
  refine (G.false_of_gap (a := firstSupport supp (k + 1)) hjo (fun _ => hI j le_rfl) hlk hmem hmin hkj
    hgap ?_ fun hk => ?_).elim
  · by_cases hkt : k + 1 = t
    · exact Or.inl hkt
    obtain ⟨hlt, he, -, -⟩ := hm (k + 1) (by omega) (by omega) hkt
    have := (heavy_iff_of_eq_Ico he).1 (hnext.resolve_left hkt)
    exact Or.inr ⟨he, by omega⟩
  · exact (G.chain_segment hm (by omega) (by omega) (fun x hx => hI x (by omega)) hk (by omega)
      (by omega) (by omega)).mono fun x hx => show x ≠ j by omega

/-- A vector after a segment is a step from it. -/
theorem isTightExpansion {j : ℕ} (hm : IsSegment supp t (j - 1)) (htj : t < j) (hjn : j ≤ n)
    (hI : ∀ i, i ≤ j → ¬ In i) : IsTightExpansion (firstSupport supp) t j := by
  obtain ⟨hl, hsj⟩ := G.eq_Ico_of_segment hm htj hjn hI
  set l := firstSupport supp j with hldef
  by_cases hsmall : l + 1 = j
  · exact Or.inl (by rw [← hldef]; exact hsmall)
  have hab : ∀ i, l + 1 < i → i < j → i ≠ t ∧ firstSupport supp i + 1 = i := fun i h1 h2 =>
    G.small_above_low hm htj hjn hI hl hsj h1 h2
  have htl : t ≤ l + 1 := by
    by_contra hlt
    exact (hab t (by omega) htj).1 rfl
  have hbig : Big (firstSupport supp) j := by simp only [Big, ← hldef]; omega
  by_cases hl1 : l + 1 = t ∨ Big (firstSupport supp) (l + 1)
  · exact Or.inr (Or.inl ⟨hbig, hl1, fun i h1 h2 => (hab i h1 h2).2⟩)
  rw [not_or] at hl1
  obtain ⟨hltl, hsl1, -, -⟩ := hm (l + 1) (by omega) (by omega) hl1.1
  have hlow1 : firstSupport supp (l + 1) = l := by
    have := hl1.2
    simp only [Big] at this
    omega
  rw [hlow1] at hsl1
  by_cases hcl : t = 1 ∧ l = 1
  · refine Or.inr (Or.inr ⟨hcl.1, hbig, hcl.2, fun i h1 h2 => ?_⟩)
    rcases Nat.lt_or_ge (l + 1) i with hlt | hge
    · exact (hab i hlt h2).2
    · rw [show i = l + 1 by omega, hlow1]
  -- otherwise `v_l` has three neighbours of which no two are adjacent
  exfalso
  have hlt : t ≤ l := by omega
  have ht1 := G.one_le
  have hjo : Other t n j := ⟨by omega, hjn, by omega⟩
  have h1o : Other t n (l + 1) := ⟨by omega, by omega, by omega⟩
  have h1I : ¬ In (l + 1) := hI _ (by omega)
  have hjI : ¬ In j := hI j le_rfl
  obtain ⟨hlj1, hlj2⟩ : Adj l (l + 1) ∧ Adj l j := by
    by_cases hlt' : l = t
    · rw [hlt']
      constructor
      · exact hlt' ▸ (G.adj_tight_Ico h1o h1I hsl1 (by omega)).1.2 (by split_ifs <;> omega)
      · exact (G.adj_tight_Ico hjo hjI hsj hl).1.2 (by split_ifs <;> omega)
    · obtain ⟨hll, hsl, -, -⟩ := hm l (by omega) (by omega) hlt'
      have hlo : Other t n l := ⟨by omega, by omega, hlt'⟩
      exact ⟨(G.adj_iff_Ico hlo h1o (by omega) hsl hsl1).1.2 (by rw [if_pos le_rfl]; omega),
        (G.adj_iff_Ico hlo hjo hl hsl hsj).1.2 (by rw [if_pos le_rfl]; omega)⟩
  obtain ⟨x, hxl, hlx, hxadj⟩ : ∃ x, x < l ∧ 1 ≤ x ∧ Adj l x := by
    by_cases hlt' : l = t
    · have h2 : 2 ≤ t := by omega
      obtain ⟨hl0, hs1, hsm1, -⟩ := hm 1 le_rfl (by omega) (by omega)
      refine ⟨1, by omega, le_rfl, hlt' ▸
        (G.adj_tight_Ico ⟨le_rfl, by omega, by omega⟩ (hI 1 (by omega)) hs1 hl0).1.2 ?_⟩
      have := hsm1 (by omega)
      split_ifs <;> omega
    · obtain ⟨hll, hsl, -, hex⟩ := hm l (by omega) (by omega) hlt'
      have hlo : Other t n l := ⟨by omega, by omega, hlt'⟩
      set a := firstSupport supp l with ha
      by_cases ha0 : a = 0
      · obtain rfl : t = 1 := by
          rcases hex (by omega) with e | ⟨-, e | e, -⟩ | ⟨e, -⟩
          · omega
          · omega
          · by_contra ht
            obtain ⟨-, -, hsm1, -⟩ := hm 1 le_rfl (by omega) (Ne.symm ht)
            have := hsm1 (by omega)
            simp only [Big, ← ha, ha0] at e
            omega
          · exact e
        refine ⟨1, by omega, le_rfl,
          G.symm _ _ ((G.adj_tight_Ico hlo (hI l (by omega)) hsl hll).1.2 ?_)⟩
        split_ifs <;> omega
      refine ⟨a, hll, by omega, G.symm _ _ ?_⟩
      by_cases hat : a = t
      · refine hat ▸ (G.adj_tight_Ico hlo (hI l (by omega)) hsl hll).1.2 ?_
        split_ifs <;> omega
      · obtain ⟨-, hsa, -, -⟩ := hm a (by omega) (by omega) hat
        refine (G.adj_iff_Ico ⟨by omega, by omega, hat⟩ hlo hll hsa hsl).1.2 ?_
        rw [if_pos le_rfl]
        omega
  have hnot : ∀ y, Other t n y → ¬ In y → supp y = Ico l y → l < y → ¬ Adj x y := by
    intro y hy hyI hsy hly hadj
    by_cases hxt : x = t
    · have := (G.adj_tight_Ico hy hyI hsy hly).1.1 (hxt ▸ hadj)
      split_ifs at this <;> omega
    · obtain ⟨hxx, hsx, -, -⟩ := hm x hlx (by omega) hxt
      have := (G.adj_iff_Ico ⟨hlx, by omega, hxt⟩ hy (by omega) hsx hsy).1.1 hadj
      rw [if_neg (by omega : ¬ l ≤ x)] at this
      omega
  have hne : ¬ Adj (l + 1) j := fun hadj => by
    have := (G.adj_iff_Ico h1o hjo (by omega) hsl1 hsj).1.1 hadj
    rw [if_pos (by omega : l ≤ l + 1)] at this
    omega
  rcases G.no_claw l x (l + 1) j (by omega) (by omega) (by omega) hxadj hlj1 hlj2 with e | e | e
  · exact hnot (l + 1) h1o h1I hsl1 (by omega) e
  · exact hnot j hjo hjI hsj hl e
  · exact hne e

/-- **Greene, Proposition 8.5.** With norm two below `t`, the vectors up to the first with a
vertex inside the tight interval form a segment. -/
theorem isSegment (hsmall : ∀ i, 1 ≤ i → i < t → supp i = {i - 1}) :
    ∀ {m}, m ≤ n → (∀ i, i ≤ m → ¬ In i) → IsSegment supp t m := by
  intro m
  induction m with
  | zero => intro _ _ i hi hi'; omega
  | succ m ih =>
    intro hmn hI i hi him hit
    have hm := ih (by omega) fun x hx => hI x (by omega)
    rcases Nat.lt_or_ge i (m + 1) with hlt | hge
    · exact hm i hi (by omega) hit
    obtain rfl : i = m + 1 := by omega
    rcases Nat.lt_or_gt_of_ne hit with hlt | hgt
    · have he : supp (m + 1) = Ico m (m + 1) := by rw [hsmall _ hi hlt]; simp
      rw [firstSupport_eq he (lt_add_one m)]
      exact ⟨lt_add_one m, he, fun _ => rfl, fun h => absurd h (by omega)⟩
    · replace hm : IsSegment supp t (m + 1 - 1) := hm
      obtain ⟨h1, h2⟩ := G.eq_Ico_of_segment hm hgt hmn hI
      exact ⟨h1, h2, fun h => absurd h (by omega), fun _ => G.isTightExpansion hm hgt hmn hI⟩

/-- Proposition 8.5 for the whole basis. -/
theorem isExpandedShape (hsmall : ∀ i, 1 ≤ i → i < t → supp i = {i - 1}) (hI : ∀ i, ¬ In i) :
    IsExpandedShape supp t n := by
  have h := G.isSegment hsmall le_rfl fun i _ => hI i
  refine ⟨firstSupport supp, fun i hi hit => ((h i hi (by have := G.le; omega) (by omega)).2.2.1 hit),
    fun j htj hjn => (h j (by omega) hjn (by omega)).2.2.2 htj, fun j hj hjn hjt => ?_⟩
  exact ⟨(h j hj hjn hjt).1, (h j hj hjn hjt).2.1⟩

end IsTightGraph

end Greene.Tight
