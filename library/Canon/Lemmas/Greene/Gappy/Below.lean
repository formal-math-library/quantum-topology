/-
The standard basis up to the gappy vector.
-/
import Canon.Lemmas.Greene.Gappy.Neighbours

/-!
# The standard basis up to the gappy vector

Lemmas 7.2 and 7.3 of Greene's paper on the lens space realisation problem: a segment ending in
the gappy vector has one of eight forms.  Instead of going through the shapes of the segment below
`g`, the proof reads each form off from the neighbours of the gappy vector and from claws at
`v_k` and `v_{k+1}`; the shapes enter only in the second form, to show that the vectors up to
`k + 1` are expansions.

## Main statements

* `Greene.Gappy.IsGapped.shape_below`: Lemmas 7.2 and 7.3.
-/

namespace Greene.Gappy

open Finset
open JustRight (Big SmallBelow IsExpandedFrom IsBaseA IsBaseB IsBaseC)
open IsUnbreakableGraph (adj_iff_of_justRight reach_iff_of_justRight adj_gap)

namespace IsGapped

variable {supp : ℕ → Finset ℕ} {low : ℕ → ℕ} {g k j n : ℕ} (h : IsGapped supp low g k j n)
include h

omit h in
/-- A set closed under adjacency contains what is connected to it. -/
theorem mem_of_reach {m a b : ℕ} {P : ℕ → Prop}
    (hP : ∀ x y, P x → JustRight.AdjWithin low m x y → P y) (ha : P a)
    (hr : JustRight.Reach low m a b) :
    P b := by
  induction hr with
  | refl => exact ha
  | tail _ e ih => exact hP _ _ ih e

/-- When all vectors below `k + 1` have norm two, that of index `k + 1` is supported from `0`. -/
theorem low_succ_of_smallBelow (hb : SmallBelow low (k + 1)) : low (k + 1) = 0 := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  refine (h.below.low_first (by omega) h.big_succ hb).resolve_right fun e => h.not_reach ?_
  exact (JustRight.reach_of_run le_rfl k hk (by omega) fun x hx hxk =>
    hb x (by omega) (by omega)).trans
    (.of_adj (JustRight.adj_of_lt (by omega) (Or.inl e)) le_rfl (by omega) (by omega) (by omega))

/-- A vector of norm at least three below `g` that is not the first has a smaller neighbour,
either at its first support index or, if that is `0`, the first one of norm at least three. -/
theorem exists_smaller_neighbour {b : ℕ} (hbg : b < g) (hb : Big low b)
    (hns : ¬ SmallBelow low b) :
    ∃ z, 1 ≤ z ∧ z < b ∧ JustRight.Adj low z b ∧ (z = low b ∨ (low b = 0 ∧ Big low z)) := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  simp only [Big] at hb
  rcases Nat.eq_zero_or_pos (low b) with h0 | hpos
  · obtain ⟨z, hz, hzb, hzs⟩ : ∃ z, 1 ≤ z ∧ z < b ∧ ¬ low z + 1 = z := by
      simpa [SmallBelow] using hns
    have hzbig : Big low z := (h.below.small_or_big hz (by omega)).resolve_left hzs
    simp only [Big] at hzbig
    exact ⟨z, hz, hzb, JustRight.adj_of_lt hzb (Or.inr ⟨by omega, hzbig⟩),
      Or.inr ⟨h0, by simp only [Big]; omega⟩⟩
  · exact ⟨low b, hpos, by omega, JustRight.adj_low (by omega), Or.inl rfl⟩

/-- Two vectors below `g`, adjacent to `v_k` or to `v_{k+1}` but not to one another, one of which
does not meet `v_g`, leave no room for a third at the same side: the claw at `k`. -/
theorem false_of_claw {c a b : ℕ} (hc : c = k ∨ c = k + 1) (ha : 1 ≤ a) (hag : a < g)
    (hb : 1 ≤ b) (hbg : b < g) (hca : JustRight.Adj low c a) (hcb : JustRight.Adj low c b)
    (hab : a ≠ b) (hnab : ¬ JustRight.Adj low a b) (hna : pairing supp a g = 0)
    (hnb : pairing supp b g = 0) : False := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  obtain ⟨e1, e2⟩ := adj_gap h.oneGap h.heavy_succ
  have hc1 : 1 ≤ c ∧ c < g := by omega
  have hgc : Adj supp c g := by rcases hc with rfl | rfl <;> [exact e1.symm; exact e2.symm]
  rcases h.graph.no_claw c a b g ⟨hc1.1, by omega⟩ ⟨ha, by omega⟩ ⟨hb, by omega⟩
      ⟨by omega, hgn⟩ hab (by omega) (by omega) ((h.adj_iff_below hc1.1 hc1.2 ha hag).2 hca)
      ((h.adj_iff_below hc1.1 hc1.2 hb hbg).2 hcb) hgc with e | e | e
  · exact hnab ((h.adj_iff_below ha hag hb hbg).1 e)
  · exact (adj_iff_of_lt hag).1 e hna
  · exact (adj_iff_of_lt hbg).1 e hnb

/-- A vector below `k` does not meet the gappy one. -/
theorem pairing_eq_zero_of_lt {z : ℕ} (hz : 1 ≤ z) (hzk : z < k) : pairing supp z g = 0 := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  rw [h.pairing_gap hz (by omega), if_neg (by omega), if_neg (by omega)]
  omega

/-- When nothing between `k + 1` and `g` has norm at least three, the vectors up to `k + 1` are
expansions from the first one of norm at least three. -/
theorem nothingShape₂ (hjk : j = k + 2)
    (hlight : ∀ i, k + 1 < i → i < g → low i + 1 = i) : IsNothingShape₂ low g k j := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  have hbk := h.big_succ
  simp only [Big] at hbk
  obtain ⟨s, hs2, hsn, hbelow, hs0, hcase⟩ := h.below.isDecomposableShape
    fun hall => h.not_reach (hall k (k + 1) hk (by omega) (by omega) (by omega))
  have hsk : s ≤ k + 1 := by
    by_contra hc
    have := hbelow (k + 1) (by omega) (by omega)
    omega
  have hsb : Big low s := by simp only [Big]; omega
  have hbase : ∀ x, 1 ≤ x → x ≤ g - 1 →
      JustRight.Reach low (g - 1) x 1 ∨ JustRight.Reach low (g - 1) x s := fun x hx hxg =>
    (h.below.reach_one_or_first hsb hbelow x hx hxg).imp (·.mono hxg) (·.mono hxg)
  have hone : JustRight.Reach low (g - 1) k 1 ∨ JustRight.Reach low (g - 1) (k + 1) 1 := by
    rcases hbase k hk (by omega) with a | a <;>
      rcases hbase (k + 1) (by omega) (by omega) with b | b
    exacts [Or.inl a, Or.inl a, Or.inr b, absurd (a.trans b.symm) h.not_reach]
  have hfirst : JustRight.Reach low (g - 1) k s ∨ JustRight.Reach low (g - 1) (k + 1) s := by
    rcases hbase k hk (by omega) with a | a <;>
      rcases hbase (k + 1) (by omega) (by omega) with b | b
    exacts [absurd (a.trans b.symm) h.not_reach, Or.inr b, Or.inl a, Or.inl a]
  refine ⟨s, hs2, hsk, hjk, hbelow, hs0, ?_, h.big_succ, fun i hi hig => hlight i (by omega) hig⟩
  rcases hcase with hexp | ⟨m, hmg, hm, hexp⟩
  · exact fun i hi hik => hexp i hi (by omega)
  exfalso
  -- a vector after `m` is supported from at least `m - 1`
  have hafter : ∀ i, m < i → i ≤ g - 1 → Big low m → m ≤ low i + 1 := by
    intro i hi hig hmb
    rcases hexp i hi hig with e | ⟨-, -, e⟩
    · omega
    · by_contra hc
      have := e m (by omega) hi
      simp only [Big] at hmb
      omega
  rcases hm with ⟨hsm, -, e1, e2, e3⟩ | ⟨rfl, hm2, -, e2, e3⟩ | ⟨hsm, -, e2, e3⟩
  · -- the vector `v_s` is isolated
    have hmb : Big low m := by simp only [Big]; omega
    have hmk : m ≤ k + 1 := by
      by_contra hc
      have := hlight m (by omega) (by omega)
      simp only [Big] at hmb
      omega
    have hclosed : ∀ x y, x = s → JustRight.AdjWithin low (g - 1) x y → y = s := by
      rintro x y rfl ⟨-, -, hy1, hyg, hadj⟩
      rcases Nat.lt_trichotomy y x with hlt | heq | hgt
      · have := hbelow y hy1 hlt
        rcases hadj.symm.of_lt hlt with e | ⟨e, e'⟩ <;> omega
      · exact heq
      · exfalso
        rcases Nat.lt_or_ge (x + 1) y with h1 | h1
        · rcases Nat.lt_trichotomy y m with h2 | rfl | h2
          · have := e3 y h1 h2
            rcases hadj.of_lt hgt with e | ⟨e, e'⟩ <;> omega
          · rcases hadj.of_lt hgt with e | ⟨e, e'⟩ <;> omega
          · have := hafter y h2 hyg hmb
            rcases hadj.of_lt hgt with e | ⟨e, e'⟩ <;> omega
        · obtain rfl : y = x + 1 := by omega
          rcases hadj.of_lt hgt with e | ⟨e, e'⟩ <;> omega
    rcases hfirst with a | a <;>
      have := mem_of_reach (P := (· = s)) hclosed rfl a.symm <;> omega
  · -- the vector `v_1` is isolated
    have hmb : Big low m := by simp only [Big]; omega
    have hmk : m ≤ k + 1 := by
      by_contra hc
      have := hlight m (by omega) (by omega)
      omega
    have hclosed : ∀ x y, x = 1 → JustRight.AdjWithin low (g - 1) x y → y = 1 := by
      rintro x y rfl ⟨-, -, hy1, hyg, hadj⟩
      by_contra hne
      have hgt : 1 < y := by omega
      rcases hadj.of_lt hgt with e | ⟨e, e'⟩ <;> [skip; omega]
      rcases Nat.lt_or_ge y 3 with h1 | h1
      · obtain rfl : y = 2 := by omega
        omega
      · rcases Nat.lt_trichotomy y m with h2 | rfl | h2
        · have := e3 y (by omega) h2
          omega
        · omega
        · have := hafter y h2 hyg hmb
          omega
    rcases hone with a | a <;>
      have := mem_of_reach (P := (· = 1)) hclosed rfl a.symm <;> omega
  · -- the vectors below `s` form a component
    have hmb : Big low m := by simp only [Big]; omega
    have hmk : m ≤ k + 1 := by
      by_contra hc
      have := hlight m (by omega) (by omega)
      omega
    have hclosed : ∀ x y, x < s → JustRight.AdjWithin low (g - 1) x y → y < s := by
      rintro x y hx ⟨hx1, -, hy1, hyg, hadj⟩
      by_contra hge
      have hlt : x < y := by omega
      have hlx := hbelow x hx1 hx
      rcases hadj.of_lt hlt with e | ⟨e, e'⟩ <;> [skip; omega]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hsy
      · omega
      · rcases Nat.lt_trichotomy y m with h2 | rfl | h2
        · have := e3 y hsy h2
          omega
        · omega
        · have := hafter y h2 hyg hmb
          omega
    rcases hone with a | a <;>
      have := mem_of_reach (P := (· < s)) hclosed (by omega) a.symm <;> omega

/-- The forms with `v_j` of norm two. -/
theorem shape_of_small (hjk : j = k + 2) (hj : low j + 1 = j) :
    IsNothingShape₁ low g k j ∨ IsNothingShape₂ low g k j ∨ IsBaseShape₃ low g k j := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  have hbk := h.big_succ
  simp only [Big] at hbk
  by_cases hex : ∃ i, j < i ∧ i < g ∧ Big low i
  swap
  · refine Or.inr (Or.inl (h.nothingShape₂ hjk fun i hi hig => ?_))
    rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with rfl | hlt
    · exact hj
    · exact (h.below.small_or_big (by omega) (by omega)).resolve_right fun e =>
        hex ⟨i, hlt, hig, e⟩
  obtain ⟨i, hji, hig, hbi⟩ := hex
  obtain ⟨rfl, hlow⟩ := h.big_above_cases hji hig hbi
  have hlights : ∀ x, j + 1 < x → x < g → low x + 1 = x := fun x hx hxg =>
    (h.below.small_or_big (by omega) (by omega)).resolve_right fun e => by
      have := (h.big_above_cases (by omega) hxg e).1
      omega
  have hsb : SmallBelow low (k + 1) := by
    rcases hlow with ⟨-, e⟩ | ⟨e1, e2⟩
    · exact e
    by_contra hns
    obtain ⟨z, hz, hzk, hadj, hzl⟩ := h.exists_smaller_neighbour (by omega) h.big_succ hns
    have hzk' : z ≠ k := fun e => h.not_adj_sides (e ▸ hadj)
    refine h.false_of_claw (Or.inr rfl) hz (by omega) (by omega) hig hadj.symm
      (JustRight.adj_of_lt (by omega) (Or.inl (by omega))) (by omega) ?_
      (h.pairing_eq_zero_of_lt hz (by omega)) ?_
    · intro e
      rcases e.of_lt (by omega) with e' | ⟨e', -⟩ <;> omega
    · rw [h.pairing_gap (by omega) hig, if_neg (by omega), if_pos (by omega)]
      omega
  have h0 := h.low_succ_of_smallBelow hsb
  rcases hlow with ⟨e, -⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨k + 1, by omega, rfl, by omega, by omega, hsb, h0,
      by rw [show k + 1 + 1 = j by omega]; omega,
      by rw [show k + 1 + 2 = j + 1 by omega]; omega, fun x hx hxg => hlights x (by omega) hxg⟩
  · exact Or.inr (Or.inr ⟨k + 1, by omega, rfl, by omega, by omega, hsb, h0,
      by rw [show k + 1 + 1 = j by omega]; omega,
      by rw [show k + 1 + 2 = j + 1 by omega]; omega, fun x hx hxg => hlights x (by omega) hxg⟩)

/-- A vector of norm at least three after `k + 1` is not supported from `k + 1` next to a further
neighbour of `v_{k+1}`. -/
theorem false_of_low_eq_succ {z i : ℕ} (hz : 1 ≤ z) (hzk : z < k)
    (hadj : JustRight.Adj low z (k + 1)) (hig : i < g) (hki : k + 1 < i) (hli : low i = k + 1)
    (hp : pairing supp i g = 0) : False := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  refine h.false_of_claw (Or.inr rfl) hz (by omega) (by omega) hig hadj.symm
    (JustRight.adj_of_lt hki (Or.inl hli)) (by omega) (fun e => ?_)
    (h.pairing_eq_zero_of_lt hz hzk) hp
  rcases e.of_lt (by omega) with e' | ⟨e', -⟩ <;> omega

/-- The vectors after `j` when `v_k` has norm at least three and `v_{k+1}` a further neighbour
`v_{k-1}`: `j = k + 2`, and the later ones below `g` have norm two. -/
theorem above_of_big {z : ℕ} (hz : 1 ≤ z) (hzk : z < k) (hadj : JustRight.Adj low z (k + 1))
    (hbk : Big low k) :
    j = k + 2 ∧ ∀ x, k + 3 ≤ x → x < g → low x + 1 = x := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  have hnsb : ¬ SmallBelow low (k + 1) := fun e => by
    have := e k hk (by omega)
    simp only [Big] at hbk
    omega
  have hj2 : j = k + 2 := by
    by_contra hne
    rcases h.below.small_or_big (by omega : 1 ≤ k + 2) (by omega) with hs | hb
    · exact h.false_of_low_eq_succ hz hzk hadj (by omega) (by omega) (i := k + 2) (by omega) (by
        rw [h.pairing_gap (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
        omega)
    · rcases h.low_of_big_lt (by omega) (by omega) hb with e | ⟨-, e⟩
      · simp only [Big] at hb; omega
      · exact hnsb e
  refine ⟨hj2, fun x hx hxg => (h.below.small_or_big (by omega) (by omega)).resolve_right
    fun hb => ?_⟩
  obtain ⟨rfl, ⟨-, e⟩ | ⟨e1, e2⟩⟩ := h.big_above_cases (by omega) hxg hb
  · exact hnsb e
  refine h.false_of_low_eq_succ hz hzk hadj hxg (by omega) (by omega) ?_
  rw [h.pairing_gap (by omega) hxg, if_neg (by omega), if_pos (by omega)]
  omega

/-- The forms with `v_j` supported from `k`. -/
theorem shape_of_low_eq (hjb : Big low j) (hlj : low j = k) :
    IsNothingShape₃ low g k j ∨ IsNothingShape₄ low g k j ∨ IsNothingShape₅ low g k j := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  have hbk := h.big_succ
  simp only [Big] at hbk
  have hjk : JustRight.Adj low k j := JustRight.adj_of_lt (by omega) (Or.inl hlj)
  have hpj : pairing supp j g = 0 := by
    rw [h.pairing_gap (by omega) hjg, if_pos (by omega), if_pos (by omega)]
    omega
  -- `v_k` has no smaller neighbour
  have hno : ∀ z, 1 ≤ z → z < k → ¬ JustRight.Adj low z k := fun z hz hzk e => by
    refine h.false_of_claw (Or.inl rfl) hz (by omega) (by omega) hjg e.symm hjk (by omega)
      (fun e' => ?_) (h.pairing_eq_zero_of_lt hz hzk) hpj
    rcases e'.of_lt (by omega) with e'' | ⟨e'', -⟩ <;> omega
  rcases h.below.small_or_big hk (by omega : k ≤ g - 1) with hks | hkb
  · have hk1 : k = 1 := by
      by_contra hne
      exact hno (k - 1) (by omega) (by omega) (JustRight.adj_of_lt (by omega) (Or.inl (by omega)))
    subst hk1
    have hsb : SmallBelow low (1 + 1) := fun x hx hx2 => by
      obtain rfl : x = 1 := by omega
      omega
    have h20 : low 2 = 0 := h.low_succ_of_smallBelow hsb
    -- no vector besides `v_j` and `v_g` of norm at least three is supported from `1`
    have hnox : ∀ x, x < g → x ≠ j → Big low x → low x ≠ 1 := fun x hxg hxj hb e => by
      simp only [Big] at hb hjb
      refine h.graph.no_heavy_run 1 1 x j g le_rfl le_rfl (by omega)
        (fun y hy hy' => by
          obtain rfl : y = 1 := by omega
          rw [(h.eq_Ico_below 1 le_rfl (by omega)).2, Nat.card_Ico]
          omega) hxj (by omega) (by omega)
        ⟨by omega, by omega, (h.heavy_iff (by omega) (by omega) (by omega)).2 (by
            simp only [Big]; omega), 1, le_rfl, le_rfl,
          (h.adj_iff_below le_rfl (by omega) (by omega) hxg).2
            (JustRight.adj_of_lt (by omega) (Or.inl e))⟩
        ⟨by omega, by omega, (h.heavy_iff (by omega) (by omega) (by omega)).2 (by
            simp only [Big]; omega), 1, le_rfl, le_rfl,
          (h.adj_iff_below le_rfl (by omega) (by omega) hjg).2 hjk⟩
        ⟨by omega, hgn, h.heavy_gap, 1, le_rfl, le_rfl, (adj_gap h.oneGap h.heavy_succ).1.symm⟩
    have hsmall : ∀ x, 3 ≤ x → x < j → low x + 1 = x := by
      intro x hx hxj
      refine (h.below.small_or_big (by omega) (by omega)).resolve_right fun hb => ?_
      have hlx : 1 < low x := by
        rcases h.low_of_big_lt (by omega) hxj hb with e | ⟨e, -⟩
        · exact e
        · exact absurd e (hnox x (by omega) (by omega) hb)
      simp only [Big] at hb
      have hxjadj : JustRight.Adj low x j := JustRight.adj_of_lt hxj (Or.inr ⟨by omega, hb⟩)
      rcases h.below.reach_one_or_first (s := 2) (by simp only [Big]; omega) hsb x (by omega)
          (by omega) with a | a
      · -- `v_1` has no neighbour below `j`
        have := mem_of_reach (P := (· = 1)) (m := x) (fun u v hu huv => by
          subst hu
          obtain ⟨-, -, hv1, hvx, hadj⟩ := huv
          by_contra hne
          rcases hadj.of_lt (by omega) with e | ⟨e, e'⟩ <;> [skip; omega]
          rcases h.below.small_or_big hv1 (by omega : v ≤ g - 1) with hvs | hvb
          · obtain rfl : v = 2 := by omega
            omega
          · exact hnox v (by omega) (by omega) hvb e) rfl a.symm
        omega
      · exact h.not_reach (((JustRight.Reach.of_adj hjk (by omega) (by omega) (by omega)
          (by omega)).trans (.of_adj hxjadj.symm (by omega) (by omega) (by omega) (by omega))).trans
          (a.mono (by omega)))
    by_cases hex : ∃ i, j < i ∧ i < g ∧ Big low i
    · obtain ⟨i, hji, hig, hbi⟩ := hex
      obtain ⟨rfl, ⟨e, -⟩ | ⟨e1, e2⟩⟩ := h.big_above_cases hji hig hbi
      · exact absurd e (hnox _ hig (by omega) hbi)
      have hlow : low (j + 1) + 1 = j := by
        by_contra hne
        have hp := h.below.pairing j (j + 1) (by omega) (by omega) (by omega) (by omega)
          (by simp only [Big] at hjb; omega)
        have hl2 : low (j + 1) + 2 = j := by omega
        -- `v_{j+1}` would join `v_j` to the run above `v_2`
        refine h.not_reach (((JustRight.Reach.of_adj hjk (by omega) (by omega) (by omega)
          (by omega)).trans
            (.of_adj (j := j + 1) ?_ (by omega) (by omega) (by omega) (by omega))).trans
          ((JustRight.Reach.of_adj (JustRight.adj_low (by omega : low (j + 1) < j + 1)).symm
            (by omega) (by omega) (by omega) (by omega)).trans
            (JustRight.reach_of_run (by omega) _ (by omega) (by omega) fun x hx hxl =>
              hsmall x (by omega) (by omega))))
        exact JustRight.adj_of_lt (by omega) (Or.inr ⟨by omega, by simp only [Big] at hjb; omega⟩)
      exact Or.inr (Or.inl ⟨rfl, hig, by omega, h20, fun x hx hxj => hsmall x hx hxj, hlj, hlow,
        fun x hx hxg => (h.below.small_or_big (by omega) (by omega)).resolve_right fun hb => by
          have := (h.big_above_cases (by omega) hxg hb).1
          omega⟩)
    · exact Or.inr (Or.inr ⟨rfl, by omega, h20, fun x hx hxj => hsmall x hx hxj, hlj,
        fun x hx hxg => (h.below.small_or_big (by omega) (by omega)).resolve_right fun hb =>
          hex ⟨x, by omega, hxg, hb⟩⟩)
  · -- `v_k` is the first vector of norm at least three
    simp only [Big] at hkb
    have hsbk : SmallBelow low k := by
      by_contra hns
      obtain ⟨z, hz, hzk, hadj, -⟩ :=
        h.exists_smaller_neighbour (by omega) (by simp only [Big]; omega) hns
      exact hno z hz hzk hadj
    have hlk : low k = 0 :=
      (h.below.low_first (by omega) (by simp only [Big]; omega) hsbk).resolve_right fun e =>
        hno 1 le_rfl (by omega) (JustRight.adj_of_lt (by omega) (Or.inl e))
    have hlk' : low (k + 1) + 1 = k := by
      by_contra hne
      refine h.not_adj_sides (JustRight.adj_of_lt (by omega) ?_)
      omega
    obtain ⟨hj2, habove⟩ := h.above_of_big (z := k - 1) (by omega) (by omega)
      (JustRight.adj_of_lt (by omega) (Or.inl (by omega))) (by simp only [Big]; omega)
    exact Or.inl ⟨k, by omega, rfl, hj2, hsbk, hlk, hlk', by rw [← hj2]; exact hlj, habove⟩

/-- The forms with `v_j` supported from below `k`. -/
theorem shape_of_low_lt (hjb : Big low j) (hlj : low j < k) :
    IsBaseShape₁ low g k j ∨ IsBaseShape₂ low g k j := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  have hbk := h.big_succ
  simp only [Big] at hbk hjb
  have hjk' : JustRight.Adj low (k + 1) j :=
    JustRight.adj_of_lt (by omega) (Or.inr ⟨by omega, hbk⟩)
  have hpj : pairing supp j g = 0 := by
    rw [h.pairing_gap (by omega) hjg, if_pos (by omega), if_pos (by omega)]
    omega
  have hp := h.below.pairing (k + 1) j (by omega) (by omega) (by omega) (by omega) hbk
  by_cases hsb : SmallBelow low (k + 1)
  · have h0 := h.low_succ_of_smallBelow hsb
    have hk1 : k = 1 := by
      by_contra hne
      refine h.not_reach ((JustRight.Reach.of_adj (j := k - 1)
        (JustRight.adj_of_lt (by omega) (Or.inl (by have := hsb k hk (by omega); omega))).symm hk
        (by omega) (by omega) (by omega)).trans ((JustRight.Reach.of_adj (j := j) ?_ (by omega)
          (by omega) (by omega) (by omega)).trans
        (.of_adj hjk'.symm (by omega) (by omega) (by omega) (by omega))))
      exact JustRight.adj_of_lt (by omega) (Or.inl (by omega))
    subst hk1
    have hlj0 : low j = 0 := by omega
    have hnox : ∀ x, 2 < x → x < g → x ≠ j → Big low x → low x ≠ 1 := by
      intro x hx hxg hxj hb e
      -- it would join `v_1` to `v_j`, hence to `v_2`
      have hadj : JustRight.Adj low x j := by
        rcases Nat.lt_or_gt_of_ne hxj with hlt | hgt
        · exact JustRight.adj_of_lt hlt (Or.inr ⟨by omega, hb⟩)
        · exact (JustRight.adj_of_lt hgt (Or.inr ⟨by omega, by omega⟩)).symm
      exact h.not_reach (((JustRight.Reach.of_adj (JustRight.adj_of_lt (by omega) (Or.inl e))
        le_rfl (by omega) (by omega) (by omega)).trans
        (.of_adj hadj (by omega) (by omega) (by omega) (by omega))).trans
        (.of_adj hjk'.symm (by omega) (by omega) (by omega) (by omega)))
    have hj3 : j = 3 := by
      by_contra hne
      rcases h.below.small_or_big (by omega : 1 ≤ 3) (by omega) with hs | hb
      · refine h.false_of_claw (Or.inr rfl) (a := 3) (by omega) (by omega) (by omega) hjg
          (JustRight.adj_of_lt (by omega) (Or.inl (by omega))) hjk' (by omega) (fun e => ?_) ?_ hpj
        · rcases e.of_lt (by omega) with e' | ⟨-, e'⟩ <;> omega
        · rw [h.pairing_gap (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
          omega
      · rcases h.low_of_big_lt (by omega) (by omega) hb with e | ⟨e, -⟩
        · simp only [Big] at hb; omega
        · exact hnox 3 (by omega) (by omega) (by omega) hb e
    subst hj3
    refine Or.inr ⟨rfl, rfl, by have := hsb 1 le_rfl (by omega); omega, h0, hlj0,
      fun x hx hxg => (h.below.small_or_big (by omega) (by omega)).resolve_right fun hb => ?_⟩
    obtain ⟨rfl, ⟨e, -⟩ | ⟨e1, e2⟩⟩ := h.big_above_cases (by omega) hxg hb
    · exact hnox _ (by omega) hxg (by omega) hb e
    refine h.false_of_claw (Or.inr rfl) (a := 3) (by omega) (by omega) (by omega) hxg hjk'
      (JustRight.adj_of_lt (by omega) (Or.inl (by omega))) (by omega) (fun e => ?_) hpj ?_
    · rcases e.of_lt (by omega) with e' | ⟨e', -⟩ <;> omega
    · rw [h.pairing_gap (by omega) hxg, if_neg (by omega), if_pos (by omega)]
      omega
  · obtain ⟨z, hz, hzk, hadj, -⟩ := h.exists_smaller_neighbour (by omega) h.big_succ hsb
    have hzk' : z ≠ k := fun e => h.not_adj_sides (e ▸ hadj)
    have hzj : JustRight.Adj low z j := by
      by_contra hne
      exact h.false_of_claw (Or.inr rfl) hz (by omega) (by omega) hjg hadj.symm hjk' (by omega) hne
        (h.pairing_eq_zero_of_lt hz (by omega)) hpj
    obtain ⟨t1, t2, t3, t4, t5⟩ :=
      h.below.of_triangle hz (by omega) (by omega) (by omega) hadj hzj hjk'
    have hkb : Big low k := by
      refine (h.below.small_or_big hk (by omega)).resolve_left fun hks => ?_
      refine h.not_reach ((JustRight.Reach.of_adj (j := z)
        (JustRight.adj_of_lt (by omega) (Or.inl (by omega))).symm hk (by omega) hz
        (by omega)).trans (.of_adj hadj hz (by omega) (by omega) (by omega)))
    have hsbk : SmallBelow low k := fun l hl hlk => t5 l hl (by omega)
    have hlk : low k = 0 := by
      refine (h.below.low_first (by omega) hkb hsbk).resolve_right fun e => h.not_reach ?_
      exact ((JustRight.Reach.of_adj (JustRight.adj_of_lt (by omega) (Or.inl e)).symm hk
        (by omega) le_rfl (by omega)).trans ((JustRight.reach_of_run le_rfl z hz (by omega)
          fun x hx hxz => t5 x (by omega) hxz).symm)).trans
        (.of_adj hadj hz (by omega) (by omega) (by omega))
    obtain ⟨hj2, habove⟩ := h.above_of_big hz (by omega) hadj hkb
    exact Or.inl ⟨k, by omega, rfl, hj2, hsbk, hlk, by omega, by rw [← hj2]; omega, habove⟩

/-- **Greene, Lemmas 7.2 and 7.3.** The possible segments up to the gappy vector. -/
theorem shape_below :
    IsNothingShape₂ low g k j ∨ IsNothingShape₁ low g k j ∨ IsNothingShape₃ low g k j ∨
      IsNothingShape₄ low g k j ∨ IsNothingShape₅ low g k j ∨ IsBaseShape₁ low g k j ∨
      IsBaseShape₂ low g k j ∨ IsBaseShape₃ low g k j := by
  rcases h.low_gap_le with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases h.shape_of_small e1 e2 with s | s | s <;> simp [s]
  rcases Nat.eq_or_lt_of_le e2 with e | e
  · rcases h.shape_of_low_eq e1 e with s | s | s <;> simp [s]
  · rcases h.shape_of_low_lt e1 e with s | s <;> simp [s]

end IsGapped

end Greene.Gappy
