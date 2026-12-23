/-
The standard basis after the gappy vector.
-/
import Canon.Lemmas.Greene.Gappy.Below

/-!
# The standard basis after the gappy vector

Proposition 7.5 of Greene's paper on the lens space realisation problem.  From the index `g` of
the gappy vector on the graph is connected, so the smaller neighbours of a later vector are
pairwise adjacent.  Hence at most the vector of index `g + 1` has norm at least three, and its
first support index is `g - 1` except in three families.

## Main statements

* `Greene.Gappy.IsGapped.small_above`: the vectors after `g + 1` have norm two.
* `Greene.Gappy.IsGapped.low_succ_gap_cases`: the vector of index `g + 1`.
-/

namespace Greene.Gappy

open Finset
open JustRight (Big SmallBelow)
open IsUnbreakableGraph (adj_gap)

namespace IsGapped

variable {supp : ℕ → Finset ℕ} {low : ℕ → ℕ} {g k j n : ℕ} (h : IsGapped supp low g k j n)
include h

/-- Two smaller neighbours of a vector after `g` are adjacent. -/
theorem adj_of_common {m a b : ℕ} (hgm : g < m) (hmn : m ≤ n) (ha : 1 ≤ a) (ham : a < m)
    (hb : 1 ≤ b) (hbm : b < m) (hab : a ≠ b) (e1 : Adj supp a m) (e2 : Adj supp b m) :
    Adj supp a b := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  have hG : HasOneGap supp low g k j (m - 1) :=
    ⟨by omega, hk, hkj, hjg, h.supp_gap, fun i hi him hne => h.eq_Ico hi (by omega) hne⟩
  have hr := fun x (hx : 1 ≤ x) (hxm : x < m) =>
    h.graph.reach_all hG (by omega) h.heavy_succ h.sep hx (by omega : x ≤ m - 1)
  exact h.graph.adj_of_reach m a b hmn ha ham hb hbm hab e1.symm e2.symm
    ((hr a ha ham).trans (hr b hb hbm).symm)

/-- The pairing of a vector with a later one, neither of them gappy. -/
theorem pairing_of_ne {i m : ℕ} (hi : 1 ≤ i) (him : i < m) (hmn : m ≤ n) (hig : i ≠ g)
    (hmg : m ≠ g) :
    pairing supp i m = ((i - max (low i) (low m) : ℕ) : ℤ) - if low m ≤ i then 1 else 0 :=
  pairing_Ico (h.eq_Ico hi (by omega) hig).2 (h.eq_Ico (by omega) hmn hmg).2 him

/-- The pairing of the gappy vector with a later one. -/
theorem pairing_gap_above {m : ℕ} (hgm : g < m) (hmn : m ≤ n) :
    pairing supp g m = ((g - max j (low m) : ℕ) : ℤ) + (if low m ≤ k then 1 else 0) -
      (if low m ≤ g then 1 else 0) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  obtain ⟨hlt, hsm⟩ := h.eq_Ico (by omega) hmn (by omega : m ≠ g)
  have hmem : g ∈ supp m ↔ low m ≤ g := by
    rw [hsm]; simp only [mem_Ico]; omega
  rw [pairing, if_congr hmem rfl rfl]
  congr 1
  by_cases hc : low m ≤ k
  · have he : supp g ∩ supp m = insert k (Ico (max j (low m)) g) := by
      ext x; simp only [hsm, h.supp_gap, mem_inter, mem_insert, mem_Ico]; omega
    rw [he, card_insert_of_notMem (by simp only [mem_Ico]; omega), Nat.card_Ico, if_pos hc]
    push_cast
    rfl
  · have he : supp g ∩ supp m = Ico (max j (low m)) g := by
      ext x; simp only [hsm, h.supp_gap, mem_inter, mem_insert, mem_Ico]; omega
    rw [he, Nat.card_Ico, if_neg hc, add_zero]

/-- A vector after `g` does not meet those below its first support index. -/
theorem pairing_eq_zero_of_lt_low {i m : ℕ} (hi : 1 ≤ i) (hgm : g < m) (hmn : m ≤ n)
    (him : i < m) (hil : i < low m) : pairing supp i m = 0 := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  by_cases hig : i = g
  · subst hig
    rw [h.pairing_gap_above hgm hmn, if_neg (by omega), if_neg (by omega)]
    omega
  · rw [h.pairing_of_ne hi him hmn hig (by omega), if_neg (by omega)]
    omega

/-- A vector after `g` is adjacent to the one at its first support index. -/
theorem adj_low_above {m : ℕ} (hgm : g < m) (hmn : m ≤ n) (hl : 1 ≤ low m) :
    Adj supp (low m) m := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  obtain ⟨hlt, -⟩ := h.eq_Ico (by omega) hmn (by omega : m ≠ g)
  refine (adj_iff_of_lt hlt).2 ?_
  by_cases hlg : low m = g
  · rw [hlg, h.pairing_gap_above hgm hmn]
    split_ifs <;> omega
  · rw [h.pairing_of_ne hl hlt hmn hlg (by omega), if_pos le_rfl]
    omega

/-- A vector of norm at least three after `g` is not supported from `0`. -/
theorem one_le_low {m : ℕ} (hgm : g < m) (hmn : m ≤ n) (hb : Big low m) : 1 ≤ low m := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  have hbk := h.big_succ
  simp only [Big] at hbk
  by_contra h0
  refine h.graph.no_heavy_triangle (k + 1) g m ⟨by omega, by omega⟩ ⟨by omega, hgn⟩
    ⟨by omega, hmn⟩ h.heavy_succ h.heavy_gap ((h.heavy_iff (by omega) hmn (by omega)).2 hb)
    (adj_gap h.oneGap h.heavy_succ).2.symm ((adj_iff_of_lt (by omega)).2 ?_)
    ((adj_iff_of_lt hgm).2 ?_)
  · rw [h.pairing_of_ne (by omega) (by omega) hmn (by omega) (by omega), if_pos (by omega)]
    omega
  · rw [h.pairing_gap_above hgm hmn, if_pos (by omega), if_pos (by omega)]
    omega

/-- No vector is supported from `g`: the claw at `v_g`. -/
theorem low_ne_gap {m : ℕ} (hgm : g < m) (hmn : m ≤ n) : low m ≠ g := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  obtain ⟨e1, e2⟩ := adj_gap h.oneGap h.heavy_succ
  intro hl
  rcases h.graph.no_claw g k (k + 1) m ⟨by omega, hgn⟩ ⟨hk, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, hmn⟩ (by omega) (by omega) (by omega) e1 e2
      (hl ▸ h.adj_low_above hgm hmn (by omega)) with e | e | e
  · exact h.not_adj_sides ((h.adj_iff_below hk (by omega) (by omega) (by omega)).1 e)
  · exact (adj_iff_of_lt (by omega)).1 e
      (h.pairing_eq_zero_of_lt_low hk hgm hmn (by omega) (by omega))
  · exact (adj_iff_of_lt (by omega)).1 e
      (h.pairing_eq_zero_of_lt_low (by omega) hgm hmn (by omega) (by omega))

/-- The vector after the gappy one has norm at least three. -/
theorem big_succ_gap (hgn : g + 1 ≤ n) : Big low (g + 1) := by
  have hlt := (h.eq_Ico (by omega : 1 ≤ g + 1) hgn (by omega)).1
  have := h.low_ne_gap (m := g + 1) (by omega) hgn
  simp only [Big]
  omega


/-- A vector supported from above `g` follows one of norm at least three: the claw at its first
support index. -/
theorem big_succ_low {m : ℕ} (hmn : m ≤ n) (hgl : g < low m) (hb : Big low m) :
    Big low (low m + 1) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  simp only [Big] at hb ⊢
  obtain ⟨hz, -⟩ := h.eq_Ico (i := low m) (by omega) (by omega) (by omega)
  have hz1 : 1 ≤ low (low m) := by
    by_contra h0
    have := h.one_le_low hgl (by omega) (by simp only [Big]; omega)
    omega
  obtain ⟨hsucc, hs⟩ := h.eq_Ico (i := low m + 1) (by omega) (by omega) (by omega)
  by_contra hc
  have hlight : low (low m + 1) = low m := by omega
  rcases h.graph.no_claw (low m) (low (low m)) (low m + 1) m ⟨by omega, by omega⟩
      ⟨hz1, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hmn⟩ (by omega) (by omega) (by omega)
      (h.adj_low_above hgl (by omega) hz1).symm
      (by
        have := h.adj_low_above (m := low m + 1) (by omega) (by omega) (by omega)
        rwa [hlight] at this)
      (h.adj_low_above (by omega) hmn (by omega)) with e | e | e
  · exact (adj_iff_of_lt (by omega)).1 e
      (h.pairing_eq_zero_of_lt_low hz1 (by omega) (by omega) (by omega) (by omega))
  · exact (adj_iff_of_lt (by omega)).1 e
      (h.pairing_eq_zero_of_lt_low hz1 (by omega) hmn (by omega) (by omega))
  · refine (adj_iff_of_lt (by omega)).1 e ?_
    rw [h.pairing_of_ne (by omega) (by omega) hmn (by omega) (by omega), if_pos (by omega)]
    omega

/-- **The vectors after `g + 1` have norm two.** -/
theorem small_above : ∀ m, g + 2 ≤ m → m ≤ n → low m + 1 = m := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hgm hmn
    by_contra hne
    have hlt := (h.eq_Ico (by omega : 1 ≤ m) hmn (by omega)).1
    have hb : Big low m := by simp only [Big]; omega
    have hl1 := h.one_le_low (by omega) hmn hb
    have hlg := h.low_ne_gap (m := m) (by omega) hmn
    have hl : low m < g := by
      by_contra hc
      have h1 := h.big_succ_low hmn (by omega) hb
      simp only [Big] at h1 hb
      have := ih (low m + 1) (by omega) (by omega) (by omega)
      omega
    have hb1 := h.big_succ_gap (by omega)
    have hh1 : Heavy supp (g + 1) := (h.heavy_iff (by omega) (by omega) (by omega)).2 hb1
    have hh : Heavy supp m := (h.heavy_iff (by omega) hmn (by omega)).2 hb
    have hl1' := h.one_le_low (Nat.lt_succ_self g) (by omega) hb1
    simp only [Big] at hb1 hb
    have hle := h.graph.pairing_le (g + 1) m (by omega) (by omega) hmn hh1 hh
    rw [h.pairing_of_ne (by omega) (by omega) hmn (by omega) (by omega), if_pos (by omega)] at hle
    have hadj1 : Adj supp (g + 1) m := (adj_iff_of_lt (by omega)).2 (by
      rw [h.pairing_of_ne (by omega) (by omega) hmn (by omega) (by omega), if_pos (by omega)]
      omega)
    have hadjl := h.adj_low_above (by omega : g < m) hmn hl1
    have hll : Adj supp (low m) (g + 1) :=
      h.adj_of_common (by omega : g < m) hmn hl1 hlt (by omega) (by omega) (by omega) hadjl hadj1
    have hls : low (low m) + 1 = low m := by
      refine (h.below.small_or_big hl1 (by omega)).resolve_right fun hbl => ?_
      exact h.graph.no_heavy_triangle (low m) (g + 1) m ⟨hl1, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, hmn⟩ ((h.heavy_iff hl1 (by omega) (by omega)).2 hbl) hh1 hh hll hadjl hadj1
    have hp := (adj_iff_of_lt (by omega)).1 hll
    rw [h.pairing_of_ne hl1 (by omega) (by omega) (by omega) (by omega)] at hp
    have hsame : low (g + 1) = low m := by split_ifs at hp <;> omega
    have hall := h.small_of_two_heavy hl1 hl hls (by omega : g + 1 ≠ m)
      ⟨by omega, by omega, hh1, hll⟩ ⟨by omega, hmn, hh, hadjl⟩ (k + 1) (by omega) (by omega)
    have := h.big_succ
    simp only [Big] at this
    omega

/-- A vector of norm at least three after `g` that misses `v_g` and is supported from `k + 1`
leaves no further neighbour to `v_{k+1}`. -/
theorem smallBelow_succ {m : ℕ} (hgm : g < m) (hmn : m ≤ n) (hl : low m = k + 1)
    (hp : pairing supp g m = 0) : SmallBelow low (k + 1) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  by_contra hns
  obtain ⟨z, hz, hzk, hadj, -⟩ := h.exists_smaller_neighbour (by omega) h.big_succ hns
  have hzk' : z ≠ k := fun e => h.not_adj_sides (e ▸ hadj)
  rcases h.graph.no_claw (k + 1) z g m ⟨by omega, by omega⟩ ⟨hz, by omega⟩ ⟨by omega, hgn⟩
      ⟨by omega, hmn⟩ (by omega) (by omega) (by omega)
      ((h.adj_iff_below hz (by omega) (by omega) (by omega)).2 hadj).symm
      (adj_gap h.oneGap h.heavy_succ).2.symm
      (hl ▸ h.adj_low_above hgm hmn (by omega)) with e | e | e
  · exact (adj_iff_of_lt (by omega)).1 e (h.pairing_eq_zero_of_lt hz (by omega))
  · exact (adj_iff_of_lt (by omega)).1 e
      (h.pairing_eq_zero_of_lt_low hz hgm hmn (by omega) (by omega))
  · exact (adj_iff_of_lt hgm).1 e hp

/-- **The vector after the gappy one** is supported from `g - 1`, or `g = j + 1` and it is
supported from `k` in a triangle, from `k + 1`, or from `j - 1`. -/
theorem low_succ_gap_cases (hgn : g + 1 ≤ n) :
    low (g + 1) + 1 = g ∨
      (g = j + 1 ∧ j = k + 2 ∧ low j + 1 = j ∧ SmallBelow low (k + 1) ∧
        (low (g + 1) = k ∨ low (g + 1) = k + 1)) ∨
      (g = j + 1 ∧ Big low j ∧ k < low (g + 1) ∧ low (g + 1) + 1 = j) := by
  obtain ⟨hgn', hk, hkj, hjg⟩ := h.bounds
  have hgm : g < g + 1 := Nat.lt_succ_self g
  have hb := h.big_succ_gap hgn
  have hl1 := h.one_le_low hgm hgn hb
  have hlne := h.low_ne_gap hgm hgn
  have hlt := (h.eq_Ico (by omega : 1 ≤ g + 1) hgn (by omega)).1
  have hh : Heavy supp (g + 1) := (h.heavy_iff (by omega) hgn (by omega)).2 hb
  simp only [Big] at hb
  have hp := h.pairing_gap_above hgm hgn
  have hle := h.graph.pairing_le g (g + 1) (by omega) hgm hgn h.heavy_gap hh
  have hadjl := h.adj_low_above hgm hgn hl1
  have hjcase := h.low_gap_le
  by_cases hp0 : pairing supp g (g + 1) = 0
  · have hlk : k < low (g + 1) := by
      rw [hp] at hp0
      split_ifs at hp0 <;> omega
    by_cases hlg : low (g + 1) + 1 = g
    · exact Or.inl hlg
    have hgj : g = j + 1 ∧ low (g + 1) < j := by
      rw [hp] at hp0
      split_ifs at hp0 <;> omega
    rcases hjcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr (Or.inl ⟨hgj.1, e1, e2,
        h.smallBelow_succ hgm hgn (by omega) hp0, Or.inr (by omega)⟩)
    · refine Or.inr (Or.inr ⟨hgj.1, e1, hlk, ?_⟩)
      have hhj : Heavy supp j := (h.heavy_iff (by omega) (by omega) (by omega)).2 e1
      have hpj := h.pairing_of_ne (i := j) (m := g + 1) (by omega) (by omega) hgn (by omega)
        (by omega)
      have hlej := h.graph.pairing_le j (g + 1) (by omega) (by omega) hgn hhj hh
      simp only [Big] at e1
      by_contra hne
      have hadjj : Adj supp j (g + 1) := (adj_iff_of_lt (by omega)).2 (by
        rw [hpj, if_pos (by omega)]
        omega)
      have hlj : Adj supp (low (g + 1)) j :=
        h.adj_of_common hgm hgn hl1 hlt (by omega) (by omega) (by omega) hadjl hadjj
      rcases h.below.small_or_big hl1 (by omega : low (g + 1) ≤ g - 1) with hs | hbl
      · have hpl := (adj_iff_of_lt hgj.2).1 hlj
        rw [h.pairing_of_ne hl1 hgj.2 (by omega) (by omega) (by omega), if_pos (by omega)] at hpl
        omega
      · exact h.graph.no_heavy_triangle (low (g + 1)) j (g + 1) ⟨hl1, by omega⟩
          ⟨by omega, by omega⟩ ⟨by omega, hgn⟩ ((h.heavy_iff hl1 (by omega) (by omega)).2 hbl)
          hhj hh hlj hadjl hadjj
  · have hgadj : Adj supp g (g + 1) := (adj_iff_of_lt hgm).2 hp0
    have hlg : Adj supp (low (g + 1)) g :=
      h.adj_of_common hgm hgn hl1 hlt (by omega) (by omega) hlne hadjl hgadj
    have hls : low (low (g + 1)) + 1 = low (g + 1) := by
      refine (h.below.small_or_big hl1 (by omega)).resolve_right fun hbl => ?_
      exact h.graph.no_heavy_triangle (low (g + 1)) g (g + 1) ⟨hl1, by omega⟩ ⟨by omega, hgn'⟩
        ⟨by omega, hgn⟩ ((h.heavy_iff hl1 (by omega) (by omega)).2 hbl) h.heavy_gap hh hlg hadjl
        hgadj
    rw [hp] at hle hp0
    have hbk := h.big_succ
    simp only [Big] at hbk
    rcases h.neighbour_cases hl1 (by omega) hlg with e | e | ⟨e, ej, -⟩ | ⟨-, -, e, -⟩
    · refine Or.inr (Or.inl ?_)
      have hgj : g = j + 1 := by split_ifs at hle hp0 <;> omega
      have hks : low k + 1 = k := e ▸ hls
      have hall := h.small_of_two_heavy hk (by omega) hks (by omega : g ≠ g + 1)
        ⟨by omega, hgn', h.heavy_gap, e ▸ hlg⟩ ⟨by omega, hgn, hh, e ▸ hadjl⟩
      refine ⟨hgj, ?_, ?_, fun x hx hxk => hall x hx (by omega), Or.inl e⟩
      all_goals
        rcases hjcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · assumption
        exfalso
        have hhj : Heavy supp j := (h.heavy_iff (by omega) (by omega) (by omega)).2 e1
        simp only [Big] at e1
        have hadjj : Adj supp j (g + 1) := (adj_iff_of_lt (by omega)).2 (by
          rw [h.pairing_of_ne (by omega) (by omega) hgn (by omega) (by omega), if_pos (by omega)]
          omega)
        exact h.graph.no_heavy_triangle j g (g + 1) ⟨by omega, by omega⟩ ⟨by omega, hgn'⟩
          ⟨by omega, hgn⟩ hhj h.heavy_gap hh (h.adj_of_common hgm hgn (by omega) (by omega)
            (by omega) (by omega) (by omega) hadjj hgadj) hadjj hgadj
    · rw [e] at hls
      omega
    · exfalso
      have := h.small_of_two_heavy hl1 (by omega) hls (by omega : g ≠ g + 1)
        ⟨by omega, hgn', h.heavy_gap, hlg⟩ ⟨by omega, hgn, hh, hadjl⟩ (k + 1) (by omega) (by omega)
      omega
    · simp only [Big] at e
      omega

end IsGapped

end Greene.Gappy
