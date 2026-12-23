/-
A breakable tight vector of index at least two.
-/
import Canon.Lemmas.Greene.Tight.Inside

/-!
# A breakable tight vector of index at least two

Proposition 8.8 of Greene's paper on the lens space realisation problem: if the tight index `t` is
at least two, the vectors below it have norm two, and some interval has a vertex of norm at least
three inside the tight one, then the standard basis is of the shape `Tight.IsBreakableShape₃`.

## Main statements

* `Greene.Tight.IsTightGraph.first_inside_many`: the first vector inside has index `t + 2`.
* `Greene.Tight.IsTightGraph.isBreakableShape₃`: Proposition 8.8.
-/

namespace Greene.Tight

open Finset Gappy JustRight

variable {supp : ℕ → Finset ℕ} {t n : ℕ} {Adj : ℕ → ℕ → Prop} {In : ℕ → Prop}

/-- The steps beyond `t` of a segment start at `t - 1` at the earliest, and the one that starts
there is the first of norm at least three. -/
theorem IsSegment.low_add_one {m x : ℕ} (hm : IsSegment supp t m) (ht : 2 ≤ t) (htx : t < x)
    (hxm : x ≤ m) :
    t ≤ firstSupport supp x + 1 ∧ (firstSupport supp x + 1 = t →
      ∀ i, t < i → i < x → firstSupport supp i + 1 = i) := by
  obtain ⟨hlt, -, -, hex⟩ := hm x (by omega) hxm (by omega)
  rcases hex htx with e | ⟨-, e, hrun⟩ | ⟨e, -⟩
  · exact ⟨by omega, fun e' => by omega⟩
  · refine ⟨?_, fun e' i h1 h2 => hrun i (by omega) h2⟩
    rcases e with e | e
    · omega
    · by_contra hc
      obtain ⟨-, -, hsm, -⟩ :=
        hm (firstSupport supp x + 1) (by omega) (by omega) (by omega)
      have := hsm (by omega)
      simp only [Big] at e
      omega
  · omega

namespace IsTightGraph

variable (G : IsTightGraph supp t n Adj In)
include G

/-- The first vector with a vertex inside the tight interval has index `t + 2`. -/
theorem first_inside_many (hsmall : ∀ x, 1 ≤ x → x < t → supp x = {x - 1}) (ht : 2 ≤ t) {g : ℕ}
    (hg : In g) (hmin : ∀ x, x < g → ¬ In x) :
    g = t + 2 ∧ supp g = insert (g - 1) (range t) ∧ Adj t g ∧
      (supp (t + 1) = {t} ∨ supp (t + 1) = {t - 1, t}) := by
  obtain ⟨hgo, -, -⟩ := G.of_inside g hg
  have hgn := hgo.2.1
  obtain ⟨hg2, hcase⟩ := G.inside_cases hsmall hg
  have hm : IsSegment supp t (g - 1) :=
    G.isSegment hsmall (by omega) fun x hx => hmin x (by omega)
  have hseg : ∀ x, t < x → x < g → Other t n x ∧ ¬ In x ∧ firstSupport supp x < x ∧
      supp x = Ico (firstSupport supp x) x := fun x h1 h2 =>
    ⟨⟨by omega, by omega, by omega⟩, hmin x h2, (hm x (by omega) (by omega) (by omega)).1,
      (hm x (by omega) (by omega) (by omega)).2.1⟩
  have hlow := fun x (h1 : t < x) (h2 : x < g) => hm.low_add_one ht h1 (by omega)
  obtain ⟨ho1, hI1, hl1, he1⟩ := hseg (g - 1) (by omega) (by omega)
  set l := firstSupport supp (g - 1)
  have h1o : Other t n 1 := ⟨le_rfl, by omega, by omega⟩
  have hs1 := hsmall 1 le_rfl (by omega)
  have ht1 : Adj t 1 := (G.adj_tight 1 h1o (G.not_inside_of_small hs1)).1.2 (by
    rw [tightPairing_of_lt hs1 le_rfl (by omega), if_pos rfl]; omega)
  -- the pairings with `g` of the segment beyond `t`
  have hp : ∀ x, t < x → x < g → pairing supp x g =
      ((supp x ∩ supp g).card : ℤ) - if x = g - 1 then 1 else 0 := fun x h1 h2 => by
    rw [pairing]
    congr 1
    refine if_congr ?_ rfl rfl
    rcases hcase with ⟨e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;>
      simp only [mem_insert, mem_singleton, mem_range] <;> omega
  rcases hcase with ⟨hgP, htg⟩ | ⟨-, hgQ, htg⟩
  swap
  · -- `{t - 1, g - 1}` would give a claw at `v_{t-1}`
    exfalso
    have hao : Other t n (t - 1) := ⟨by omega, by omega, by omega⟩
    have hsa := hsmall (t - 1) (by omega) (by omega)
    have hga : Adj (t - 1) g := G.adj_first hgo (by omega) (by rw [hgQ]; simp)
      (fun x hx => by rw [hgQ] at hx; simp at hx; omega) (fun e => absurd e (by omega))
    have hla : l + 1 = t := by
      by_contra hne
      have hlt := (hlow (g - 1) (by omega) (by omega)).1
      have hadj : Adj g (g - 1) := G.symm _ _ ((G.adj_pairing ho1 hgo (by omega)).1.2 (by
        rw [hp (g - 1) (by omega) (by omega), if_pos rfl, he1, hgQ]
        have : Ico l (g - 1) ∩ ({t - 1, g - 1} : Finset ℕ) = ∅ := by
          ext y
          simp only [mem_inter, mem_Ico, mem_insert, mem_singleton, notMem_empty, iff_false]
          omega
        rw [this, card_empty]
        decide))
      have := G.adj_of_chain g (t - 1) (g - 1) (G.symm _ _ hga) hadj (by omega)
        (G.chain_avoid hsmall (by omega) (by omega) (by omega) (by omega) (by omega) hgn)
      exact G.not_adj_of_lt_low (x := t - 1) (by omega) (show t - 1 < l by omega) ho1 hI1 hl1
        (fun z hz => by rw [he1, mem_Ico] at hz; exact hz.1) this
    have a1 : Adj (t - 1) (g - 1) := G.adj_first ho1 (by omega)
      (he1 ▸ mem_Ico.2 ⟨by omega, by omega⟩) (fun x hx => by rw [he1, mem_Ico] at hx; omega)
      (fun e => absurd e (by omega))
    have n1 : ¬ Adj (g - 1) g := fun h => (G.adj_pairing ho1 hgo (by omega)).1.1 h (by
      rw [hp (g - 1) (by omega) (by omega), if_pos rfl, he1, hgQ]
      have : Ico l (g - 1) ∩ ({t - 1, g - 1} : Finset ℕ) = {t - 1} := by
        ext y
        simp only [mem_inter, mem_Ico, mem_insert, mem_singleton]
        omega
      rw [this, card_singleton]
      decide)
    by_cases ht2 : t = 2
    · subst ht2
      rcases G.no_claw 1 (g - 1) g 2 (by omega) (by omega) (by omega) a1 hga (G.symm _ _ ht1)
        with h | h | h
      · exact n1 h
      · refine (G.adj_tight (g - 1) ho1 hI1).1.1 (G.symm _ _ h) ?_
        rw [tightPairing_Ico he1 hl1]
        split_ifs <;> omega
      · exact htg (G.symm _ _ h)
    · have hbo : Other t n (t - 2) := ⟨by omega, by omega, by omega⟩
      have hsb := hsmall (t - 2) (by omega) (by omega)
      have a3 : Adj (t - 1) (t - 2) := G.symm _ _ (G.adj_first hao (by omega)
        (by rw [hsa]; simp; omega) (fun x hx => by rw [hsa, mem_singleton] at hx; omega)
        (fun e => absurd e (by omega)))
      rcases G.no_claw (t - 1) (g - 1) g (t - 2) (by omega) (by omega) (by omega) a1 hga a3
        with h | h | h
      · exact n1 h
      · exact G.not_adj_of_lt_low (x := t - 2) (by omega) (show t - 2 < l by omega) ho1 hI1 hl1
          (fun z hz => by rw [he1, mem_Ico] at hz; exact hz.1) (G.symm _ _ h)
      · refine (G.adj_pairing hbo hgo (by omega)).1.1 (G.symm _ _ h) ?_
        rw [pairing, hsb, hgQ, if_neg (by simp; omega),
          disjoint_iff_inter_eq_empty.1 (by simp; omega), card_empty]
        rfl
  -- the end piece
  have hcard : ∀ x, t < x → x < g → (supp x ∩ supp g).card = t - firstSupport supp x := by
    intro x h1 h2
    obtain ⟨-, -, hlx, hex⟩ := hseg x h1 h2
    have : supp x ∩ supp g = Ico (firstSupport supp x) t := by
      rw [hgP]
      conv_lhs => rw [hex]
      ext y
      simp only [mem_inter, mem_Ico, mem_insert, mem_range]
      omega
    rw [this, Nat.card_Ico]
  have hnot : ∀ x, t < x → x + 1 < g → firstSupport supp x + 1 ≠ t := by
    intro x h1 h2 he
    obtain ⟨hxo, hxI, hlx, hex⟩ := hseg x h1 (by omega)
    have hgx : Adj g x := G.symm _ _ ((G.adj_pairing hxo hgo (by omega)).1.2 (by
      rw [hp x h1 (by omega), hcard x h1 (by omega), if_neg (by omega)]
      omega))
    have := G.adj_of_chain g t x (G.symm _ _ htg) hgx (by omega)
      (G.chain_avoid hsmall (by omega) (by omega) (by omega) (by omega) (by omega) hgn)
    refine (G.adj_tight x hxo hxI).1.1 this ?_
    rw [tightPairing_Ico hex hlx]
    split_ifs <;> omega
  have hg : g = t + 2 := by
    by_contra hne
    by_cases hlt : l + 1 = t
    · -- then `v_{t+1}` has norm two, and gives a claw at `v_t`
      have e1 := (hlow (g - 1) (by omega) (by omega)).2 hlt (t + 1) (by omega) (by omega)
      obtain ⟨hxo, hxI, hlx, hex⟩ := hseg (t + 1) (by omega) (by omega)
      have a1 : Adj t (t + 1) := (G.adj_tight _ hxo hxI).1.2 (by
        rw [tightPairing_Ico hex hlx]
        split_ifs <;> omega)
      rcases G.no_claw t 1 (t + 1) g (by omega) (by omega) (by omega) ht1 a1 htg with h | h | h
      · exact G.not_adj_of_lt_low le_rfl (show 1 < firstSupport supp (t + 1) by omega) hxo hxI hlx
          (fun z hz => by rw [hex, mem_Ico] at hz; exact hz.1) h
      · refine (G.adj_pairing h1o hgo (by omega)).1.1 h ?_
        rw [pairing, hs1, hgP, if_pos (by simp; omega),
          inter_eq_left.2 (singleton_subset_iff.2 (by simp; omega)), card_singleton]
        rfl
      · refine (G.adj_pairing hxo hgo (by omega)).1.1 h ?_
        rw [hp (t + 1) (by omega) (by omega), hcard (t + 1) (by omega) (by omega),
          if_neg (by omega)]
        omega
    · have hlt' := (hlow (g - 1) (by omega) (by omega)).1
      have hadj : Adj g (g - 1) := G.symm _ _ ((G.adj_pairing ho1 hgo (by omega)).1.2 (by
        rw [hp (g - 1) (by omega) (by omega), hcard (g - 1) (by omega) (by omega), if_pos rfl]
        omega))
      have hh := G.adj_of_chain g t (g - 1) (G.symm _ _ htg) hadj (by omega)
        (G.chain_avoid hsmall (by omega) (by omega) (by omega) (by omega) (by omega) hgn)
      have hv := (G.adj_tight _ ho1 hI1).1.1 hh
      rw [tightPairing_Ico he1 hl1] at hv
      have hl : l = t := by split_ifs at hv <;> omega
      obtain ⟨-, -, -, hex⟩ := hm (g - 1) (by omega) le_rfl (by omega)
      rcases hex (by omega) with e | ⟨-, e | e, -⟩ | ⟨e, -⟩
      · omega
      · omega
      · obtain ⟨hxo, hxI, hlx, -⟩ := hseg (t + 1) (by omega) (by omega)
        have := hnot (t + 1) (by omega) (by omega)
        have := (hlow (t + 1) (by omega) (by omega)).1
        have e' : firstSupport supp (g - 1) = t := hl
        rw [e'] at e
        simp only [Big] at e
        omega
      · omega
  subst hg
  refine ⟨rfl, hgP, htg, ?_⟩
  obtain ⟨-, -, hlx, hex⟩ := hseg (t + 1) (by omega) (by omega)
  have := (hlow (t + 1) (by omega) (by omega)).1
  rcases (by omega : firstSupport supp (t + 1) = t ∨ firstSupport supp (t + 1) = t - 1) with e | e
  · refine Or.inl ?_
    rw [hex, e]
    simp
  · refine Or.inr ?_
    rw [hex, e]
    ext y
    simp
    omega

/-- **Greene, Proposition 8.8.** -/
theorem isBreakableShape₃ (hsmall : ∀ x, 1 ≤ x → x < t → supp x = {x - 1}) (ht : 2 ≤ t) {g : ℕ}
    (hg : In g) (hmin : ∀ x, x < g → ¬ In x) : IsBreakableShape₃ supp t n := by
  obtain ⟨rfl, hgP, htg, ht1⟩ := G.first_inside_many hsmall ht hg hmin
  obtain ⟨hgo, -, -⟩ := G.of_inside _ hg
  have hgn : t + 2 ≤ n := hgo.2.1
  have hgP' : supp (t + 2) = insert (t + 1) (range t) := by rw [hgP]; rfl
  have memg : ∀ x, x ∈ supp (t + 2) ↔ x = t + 1 ∨ x < t := fun x => by rw [hgP']; simp
  have hIn : ∀ x, In x → x = t + 2 ∨ (x = t + 3 ∧ supp x = {t - 1, t + 2} ∧ ¬ Adj t x) := by
    intro x hx
    rcases Nat.lt_trichotomy x (t + 2) with h | h | h
    · exact absurd hx (hmin x h)
    · exact Or.inl h
    · obtain ⟨e, e', e''⟩ := G.eq_succ_of_inside hsmall hg hgP htg hx h
      exact Or.inr ⟨e, e', e'' ht⟩
  have ho1 : Other t n (t + 1) := ⟨by omega, by omega, by omega⟩
  have hI1 : ¬ In (t + 1) := hmin _ (by omega)
  obtain ⟨a, ha, hat, he1⟩ : ∃ a, a < t + 1 ∧ t ≤ a + 1 ∧ supp (t + 1) = Ico a (t + 1) := by
    rcases ht1 with e | e
    · exact ⟨t, by omega, by omega, by rw [e]; simp⟩
    · exact ⟨t - 1, by omega, by omega, by rw [e]; ext; simp; omega⟩
  have hseg : ∀ x, 1 ≤ x → x < t + 2 → x ≠ t → supp x = Ico (firstSupport supp x) x := by
    intro x h1 h2 h3
    rcases Nat.lt_or_gt_of_ne h3 with h | h
    · have e : supp x = Ico (x - 1) x := by rw [hsmall x h1 h]; ext; simp; omega
      rw [firstSupport_eq e (by omega)]
      exact e
    · obtain rfl : x = t + 1 := by omega
      rw [firstSupport_eq he1 ha]
      exact he1
  have hv1 : pairing supp (t + 1) (t + 2) = ((t - a : ℕ) : ℤ) - 1 := by
    have : supp (t + 1) ∩ supp (t + 2) = Ico a t := by
      ext x
      simp only [mem_inter, memg, he1, mem_Ico]
      omega
    rw [pairing, this, Nat.card_Ico, if_pos ((memg _).2 (Or.inl rfl))]
  obtain ⟨top, htop, htop', hbig, hhead⟩ : ∃ top, (t + 2 = top ∨ t + 2 + 1 = top) ∧ In top ∧
      (In (t + 3) → top = t + 3) ∧
      (top = t + 2 ∨ (top = t + 3 ∧ supp (t + 3) = {t - 1, t + 2})) := by
    by_cases h : In (t + 3)
    · refine ⟨t + 3, Or.inr rfl, h, fun _ => rfl, Or.inr ⟨rfl, ?_⟩⟩
      rcases hIn _ h with e | ⟨-, e, -⟩
      · omega
      · exact e
    · exact ⟨t + 2, Or.inl rfl, hg, fun e => absurd e h, Or.inl rfl⟩
  have honly : ∀ x, In x → x = t + 2 ∨ x = top := fun x hx => by
    rcases hIn x hx with e | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr (by rw [hbig (e ▸ hx), e])
  obtain ⟨k, rfl, htail⟩ : ∃ k, k = t + 1 ∧ HasTail supp n k top := by
    refine G.exists_tail hsmall (K := fun k => k = t + 1) (k₀ := t + 1) rfl htop hg htop' honly
      hseg ?_ ?_
    · intro j k hj hjo hlk hmem hgap hkI
      have hjI : ¬ In j := fun h => by rcases honly j h with e | e <;> omega
      have hjn := hjo.2.1
      obtain ⟨-, hmn, -⟩ := G.eq_Ico_or_gap hjo
      set l := firstSupport supp j
      have hlm : l ∈ supp j := hmem (mem_Ico.2 ⟨le_rfl, by omega⟩)
      have hv := (G.adj_tight j hjo hjI)
      rcases hIn _ hkI with e | ⟨e, hQ, hna⟩
      · -- a gap at `g`
        obtain rfl : k = t + 1 := by omega
        obtain ⟨hadj, h1, h2⟩ := G.adj_pairing hgo hjo (by omega)
        have hkm : t + 1 ∈ supp j := hmem (mem_Ico.2 ⟨hlk, by omega⟩)
        rw [pairing, if_neg hgap, sub_zero] at h1 h2 hadj
        have hl : t ≤ l := by
          by_contra hlt
          have : ({l, t + 1} : Finset ℕ) ⊆ supp (t + 2) ∩ supp j := fun x hx => by
            rcases mem_insert.1 hx with rfl | hx
            · exact mem_inter.2 ⟨(memg _).2 (Or.inr (by omega)), hlm⟩
            · rw [mem_singleton.1 hx]
              exact mem_inter.2 ⟨(memg _).2 (Or.inl rfl), hkm⟩
          have := card_le_card this
          rw [card_pair (by omega)] at this
          omega
        have hone : 1 ≤ (supp (t + 2) ∩ supp j).card :=
          card_pos.2 ⟨t + 1, mem_inter.2 ⟨(memg _).2 (Or.inl rfl), hkm⟩⟩
        have hlj : Adj j l := G.symm _ _
          (G.adj_first hjo (by omega) hlm hmn fun _ => hjI)
        have hgj : Adj j (t + 2) := G.symm _ _ (hadj.2 (by omega))
        obtain ⟨hlg, hpos⟩ := G.pair_pos_of_chain hlj hgj (by omega)
          (G.chain_avoid hsmall (by omega) (by omega) (by omega) (by omega) (by omega) hjn)
        rcases (by omega : l = t ∨ l = t + 1) with hlt | hlt
        · -- a negative triangle
          rw [hlt, pair_self_left, pair_comm (i := j) (j := t) (by omega), pair_self_left,
            pair_comm (i := t + 2) (j := j) (by omega), pair_comm (i := j) (j := t + 2) (by omega),
            pair_of_lt (by omega) hjo.2.2 (by omega), pairing, if_neg hgap, sub_zero] at hpos
          have htj : tightPairing supp t j = -1 := by
            have h0 : supp j ∩ range t = ∅ := by
              ext z
              simp only [mem_inter, mem_range, notMem_empty, iff_false, not_and]
              intro hz
              have := hmn z hz
              omega
            rw [tightPairing, h0, if_neg (fun h => by have := hmn 0 h; omega),
              if_pos (Or.inr (hlt ▸ hlm))]
            rfl
          have htg' : tightPairing supp t (t + 2) = (t : ℤ) + 1 := by
            have h0 : supp (t + 2) ∩ range t = range t := by
              ext z
              simp only [mem_inter, memg, mem_range]
              omega
            rw [tightPairing, h0, card_range, if_pos ((memg 0).2 (Or.inr (by omega))),
              if_neg (not_or.2 ⟨by omega, fun h => by have := (memg t).1 h; omega⟩), sub_zero]
          rw [htj, htg', show (supp (t + 2) ∩ supp j).card = 1 by omega] at hpos
          push_cast at hpos
          omega
        · rw [hlt] at hlg hlj
          have hp := (G.adj_pairing ho1 hgo (by omega)).1.1 hlg
          rw [hv1] at hp
          have hta : Adj t (t + 1) := (G.adj_tight _ ho1 hI1).1.2 (by
            rw [tightPairing_Ico he1 ha]
            split_ifs <;> omega)
          have := G.adj_of_chain (t + 2) t j (G.symm _ _ htg) (G.symm _ _ hgj) (by omega)
            ((Chain.single (P := fun x => x ≠ t + 2) hta (by omega) (by omega)).trans
              (.single (G.symm _ _ hlj) (by omega) (by omega)))
          refine hv.1.1 this ?_
          have h0 : supp j ∩ range t = ∅ := by
            ext z
            simp only [mem_inter, mem_range, notMem_empty, iff_false, not_and]
            intro hz
            have := hmn z hz
            omega
          rw [tightPairing, h0, if_neg (fun h => by have := hmn 0 h; omega),
            if_neg (not_or.2 ⟨by omega, fun h => by have := hmn t h; omega⟩), card_empty]
          rfl
      · -- a gap at `g + 1`
        obtain rfl : k = t + 2 := by omega
        have htop3 : top = t + 3 := hbig hkI
        have hho : Other t n (t + 2 + 1) := (G.of_inside _ hkI).1
        obtain ⟨hadj, h1, h2⟩ := G.adj_pairing hho hjo (by omega)
        rw [pairing, if_neg hgap, sub_zero] at h1 h2 hadj
        have hkm : t + 2 ∈ supp j := hmem (mem_Ico.2 ⟨hlk, by omega⟩)
        have hl : t ≤ l := by
          by_contra hlt
          have : ({t - 1, t + 2} : Finset ℕ) ⊆ supp (t + 2 + 1) ∩ supp j := by
            rw [hQ]
            refine subset_inter (subset_refl _) fun x hx => ?_
            rcases mem_insert.1 hx with rfl | hx
            · exact hmem (mem_Ico.2 ⟨by omega, by omega⟩)
            · rw [mem_singleton.1 hx]
              exact hkm
          have := card_le_card this
          rw [card_pair (by omega)] at this
          omega
        have hone : 1 ≤ (supp (t + 2 + 1) ∩ supp j).card :=
          card_pos.2 ⟨t + 2, mem_inter.2 ⟨by rw [hQ]; simp, hkm⟩⟩
        have hlj : Adj j l := G.symm _ _ (G.adj_first hjo (by omega) hlm hmn fun _ => hjI)
        have hhj : Adj j (t + 2 + 1) := G.symm _ _ (hadj.2 (by omega))
        obtain ⟨hlh, hpos⟩ := G.pair_pos_of_chain hlj hhj (by omega)
          (G.chain_avoid hsmall (by omega) (by omega) (by omega) (by omega) (by omega) hjn)
        rcases (by omega : l = t ∨ l = t + 1 ∨ l = t + 2) with hlt | hlt | hlt
        · exact hna (hlt ▸ hlh)
        · rw [hlt] at hlh hlj hpos hlm
          have hz : supp (t + 1) ∩ supp (t + 2 + 1) = Ico a t := by
            rw [he1, hQ]
            ext x
            simp only [mem_inter, mem_Ico, mem_insert, mem_singleton]
            omega
          have hm1 : supp (t + 1) ∩ supp j = ∅ := by
            ext z
            simp only [mem_inter, notMem_empty, iff_false, not_and]
            intro hz hzj
            have := hmn z hzj
            rw [he1, mem_Ico] at hz
            omega
          rw [pair_comm (i := j) (j := t + 1) (by omega), pair_of_lt (i := t + 1) (j := j) (by omega) hjo.2.2 (by omega),
            pair_of_lt (i := t + 1) (j := t + 2 + 1) (by omega) (by omega) (by omega),
            pair_of_lt (i := t + 2 + 1) (j := j) (by omega) hjo.2.2 (by omega),
            pairing, hm1, if_pos hlm, card_empty, pairing, hz, Nat.card_Ico,
            if_neg (by rw [hQ]; simp; omega), pairing, if_neg hgap, sub_zero, sub_zero] at hpos
          have h3 : (supp (t + 2 + 1) ∩ supp j).card = 1 := by omega
          rw [h3] at hpos
          push_cast at hpos
          omega
        · rw [hlt] at hlh
          refine (G.adj_pairing hgo hho (by omega)).1.1 hlh ?_
          have : supp (t + 2) ∩ supp (t + 2 + 1) = {t - 1} := by
            rw [hQ]
            ext x
            simp only [mem_inter, memg, mem_insert, mem_singleton]
            omega
          rw [pairing, this, card_singleton, if_pos (by rw [hQ]; simp)]
          rfl
    · intro j l hj hjo hej hlj hlg
      have hjI : ¬ In j := fun h => by rcases honly j h with e | e <;> omega
      have hjn := hjo.2.1
      obtain ⟨htj, h1, h2⟩ : (Adj t j ↔ tightPairing supp t j ≠ 0) ∧
          -1 ≤ tightPairing supp t j ∧ tightPairing supp t j ≤ 1 :=
        ⟨(G.adj_tight j hjo hjI).1, abs_le.1 (G.adj_tight j hjo hjI).2⟩
      obtain ⟨hgj, g1, g2⟩ := G.adj_pairing hgo hjo (by omega)
      have hp : pairing supp (t + 2) j = ((t - l : ℕ) : ℤ) := by
        have : supp (t + 2) ∩ supp j = Ico l t ∪ (if l ≤ t + 1 then {t + 1} else ∅) := by
          rw [hej, if_pos (by omega)]
          ext x
          simp only [mem_inter, memg, mem_Ico, mem_union, mem_singleton]
          omega
        rw [pairing, this, if_pos (by omega), card_union_of_disjoint (by simp),
          card_singleton, Nat.card_Ico, if_pos (by rw [hej, mem_Ico]; omega)]
        omega
      rw [hp] at hgj g1 g2
      rw [tightPairing_Ico hej (by omega)] at htj h1 h2
      by_cases hl : l = t + 1
      · exact ⟨hl, by omega⟩
      exfalso
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero fun e => by subst e; omega
      have hlj' : Adj l j := G.adj_first hjo hl1 (hej ▸ mem_Ico.2 ⟨le_rfl, by omega⟩)
        (fun x hx => by rw [hej, mem_Ico] at hx; exact hx.1) fun _ => hjI
      by_cases hlt : l = t
      · subst hlt
        have hs1 := hsmall 1 le_rfl (by omega)
        have h1o : Other l n 1 := ⟨le_rfl, by omega, by omega⟩
        rcases G.no_claw l 1 (l + 2) j (by omega) (by omega) (by omega)
          ((G.adj_tight 1 h1o (G.not_inside_of_small hs1)).1.2 (by
            rw [tightPairing_of_lt hs1 le_rfl (by omega), if_pos rfl]; omega))
          htg hlj' with h | h | h
        · refine (G.adj_pairing h1o hgo (by omega)).1.1 h ?_
          rw [pairing, hs1, if_pos ((memg 1).2 (Or.inr (by omega))),
            inter_eq_left.2 (singleton_subset_iff.2 ((memg _).2 (Or.inr (by omega)))), card_singleton]
          rfl
        · exact G.not_adj_of_lt_low le_rfl (show 1 < l by omega) hjo hjI (by omega)
            (fun z hz => by rw [hej, mem_Ico] at hz; exact hz.1) h
        · exact hgj.1 h (by omega)
      · -- `l = t - 1`
        have hlt' : l + 1 = t := by omega
        have := G.adj_of_chain j l (t + 2) (G.symm _ _ hlj') (G.symm _ _ (hgj.2 (by omega)))
          (by omega) (G.chain_avoid hsmall (by omega) hl1 (by omega) (by omega) (by omega) hjn)
        refine (G.adj_pairing ⟨hl1, by omega, by omega⟩ hgo (by omega)).1.1 this ?_
        rw [pairing, hsmall l hl1 (by omega), if_pos ((memg l).2 (Or.inr (by omega))),
          inter_eq_left.2 (singleton_subset_iff.2 ((memg _).2 (Or.inr (by omega)))), card_singleton]
        rfl
  refine ⟨ht, hgn, hsmall, ht1, hgP', ?_⟩
  rcases hhead with rfl | ⟨rfl, e⟩
  · exact Or.inl htail
  · exact Or.inr ⟨(G.of_inside _ htop').1.2.1, e, htail⟩

end IsTightGraph

end Greene.Tight
