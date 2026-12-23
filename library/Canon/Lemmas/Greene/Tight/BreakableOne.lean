/-
A breakable tight vector of index one.
-/
import Canon.Lemmas.Greene.Tight.Inside

/-!
# A breakable tight vector of index one

Propositions 8.6 and 8.7 of Greene's paper on the lens space realisation problem: if the tight
index is `1` and some interval has a vertex of norm at least three inside the tight one, then the
standard basis is of the shape `Tight.IsBreakableShape₁` or `Tight.IsBreakableShape₂`.

## Main statements

* `Greene.Tight.IsTightGraph.first_inside_one`: the two ways in which the first vector inside
  appears.
* `Greene.Tight.IsTightGraph.isBreakableShape_one`: Propositions 8.6 and 8.7.
-/

namespace Greene.Tight

open Finset Gappy JustRight

variable {supp : ℕ → Finset ℕ} {n : ℕ} {Adj : ℕ → ℕ → Prop} {In : ℕ → Prop}

namespace IsTightGraph

variable (G : IsTightGraph supp 1 n Adj In)
include G

/-- The first vector with a vertex inside the tight interval is `-e_{s+1} + e_s + e₀`, where
`v_s` is the first vector of norm at least three, with support `[a, s)` for `a ≤ 1`. -/
theorem first_inside_one {g : ℕ} (hg : In g) (hmin : ∀ x, x < g → ¬ In x) :
    ∃ s a, g = s + 1 ∧ 2 ≤ s ∧ supp g = {0, s} ∧ Adj 1 g ∧ supp s = Ico a s ∧
      (a = 1 ∨ (a = 0 ∧ s = 2)) ∧ (∀ i, 2 ≤ i → i < s → supp i = {i - 1}) ∧
      ∀ x, 1 ≤ x → x < g → x ≠ 1 → supp x = Ico (firstSupport supp x) x := by
  have hsmall : ∀ x, 1 ≤ x → x < 1 → supp x = {x - 1} := fun x h1 h2 => by omega
  obtain ⟨hgo, -, -⟩ := G.of_inside g hg
  have hgn := hgo.2.1
  obtain ⟨hg2, hcase⟩ := G.inside_cases hsmall hg
  obtain ⟨hgP, htg⟩ := hcase.resolve_right fun h => by omega
  obtain ⟨s, rfl⟩ : ∃ s, g = s + 1 := ⟨g - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hgP
  have hgP' : supp (s + 1) = {0, s} := by
    rw [hgP]
    ext x
    simp
    omega
  have hm : IsSegment supp 1 s := G.isSegment hsmall (by omega) fun x hx => hmin x (by omega)
  obtain ⟨hl, hes, -, hex⟩ := hm s (by omega) le_rfl (by omega)
  have hso : Other 1 n s := ⟨by omega, by omega, by omega⟩
  have hsI := hmin s (by omega)
  set l := firstSupport supp s with hldef
  have hseg : ∀ x, 1 ≤ x → x < s + 1 → x ≠ 1 → supp x = Ico (firstSupport supp x) x :=
    fun x h1 h2 h3 => (hm x h1 (by omega) h3).2.1
  have hsmallrun : ∀ i, 2 ≤ i → i < s → firstSupport supp i + 1 = i → supp i = {i - 1} := by
    intro i h1 h2 e
    rw [(hm i (by omega) h2.le (by omega)).2.1, show firstSupport supp i = i - 1 by omega]
    ext x
    simp
    omega
  have hp : pairing supp s (s + 1) = (if l = 0 then 1 else 0) - 1 := by
    have : supp s ∩ supp (s + 1) = if l = 0 then {0} else ∅ := by
      rw [hes, hgP']
      ext x
      split_ifs <;> simp <;> omega
    rw [pairing, this, if_pos (show s ∈ supp (s + 1) by rw [hgP']; simp)]
    split_ifs <;> simp
  by_cases hl0 : l = 0
  · have hrun : ∀ i, 1 < i → i < s → firstSupport supp i + 1 = i := by
      rcases hex (by omega) with e | ⟨-, -, hrun⟩ | ⟨-, -, e, -⟩
      · omega
      · exact fun i h1 h2 => hrun i (by omega) h2
      · omega
    by_cases hs : s = 2
    · exact ⟨s, l, rfl, by omega, hgP', htg, hes, Or.inr ⟨hl0, hs⟩,
        fun i h1 h2 => by omega, hseg⟩
    exfalso
    have h2o : Other 1 n 2 := ⟨by omega, by omega, by omega⟩
    have he2 := hsmallrun 2 le_rfl (by omega) (hrun 2 (by omega) (by omega))
    have a1 : Adj 1 2 := G.adj_first h2o le_rfl (by rw [he2]; simp)
      (fun x hx => by rw [he2, mem_singleton] at hx; omega)
      (fun _ => G.not_inside_of_small he2)
    have a2 : Adj 1 s := (G.adj_tight s hso hsI).1.2 (by
      rw [tightPairing_Ico hes hl]; split_ifs <;> omega)
    rcases G.no_claw 1 2 s (s + 1) (by omega) (by omega) (by omega) a1 a2 htg with h | h | h
    · refine (G.adj_pairing h2o hso (by omega)).1.1 h ?_
      rw [pairing, he2, hes, if_pos (by simp; omega),
        inter_eq_left.2 (singleton_subset_iff.2 (by simp; omega)), card_singleton]
      rfl
    · refine (G.adj_pairing h2o hgo (by omega)).1.1 h ?_
      rw [pairing, he2, hgP', if_neg (by simp; omega),
        disjoint_iff_inter_eq_empty.1 (by simp; omega), card_empty]
      rfl
    · refine (G.adj_pairing hso hgo (by omega)).1.1 h ?_
      rw [hp, if_pos hl0]
      rfl
  · have hgs : Adj (s + 1) s := G.symm _ _ ((G.adj_pairing hso hgo (by omega)).1.2 (by
      rw [hp, if_neg hl0]; omega))
    have h1s := G.adj_of_chain (s + 1) 1 s (G.symm _ _ htg) hgs (by omega)
      (G.chain_avoid hsmall (by omega) le_rfl (by omega) (by omega) (by omega) hgn)
    have hv := (G.adj_tight s hso hsI).1.1 h1s
    rw [tightPairing_Ico hes hl] at hv
    have hl1 : l = 1 := by split_ifs at hv <;> omega
    refine ⟨s, l, rfl, by omega, hgP', htg, hes, Or.inl hl1, fun i h1 h2 => ?_, hseg⟩
    rcases hex (by omega) with e | ⟨-, e, hrun⟩ | ⟨-, -, -, hrun⟩
    · omega
    · -- then `v_2` would be a neighbour of `v_g`, and not of `v_s`
      exfalso
      rw [← hldef, hl1] at e
      rcases e with e | e
      · omega
      have h2o : Other 1 n 2 := ⟨by omega, by omega, by omega⟩
      obtain ⟨-, he2, -, -⟩ := hm 2 (by omega) (by omega) (by omega)
      change firstSupport supp 2 + 2 ≤ 2 at e
      rw [show firstSupport supp 2 = 0 by omega] at he2
      have h2g : Adj (s + 1) 2 := G.symm _ _ ((G.adj_pairing h2o hgo (by omega)).1.2 (by
        have : supp 2 ∩ supp (s + 1) = {0} := by
          rw [he2, hgP']
          ext x
          simp
          omega
        rw [pairing, this, if_neg (by rw [hgP']; simp; omega), card_singleton]
        decide))
      have := G.adj_of_chain (s + 1) 2 s h2g hgs (by omega)
        (G.chain_avoid hsmall (by omega) (by omega) (by omega) (by omega) (by omega) hgn)
      refine (G.adj_pairing h2o hso (by omega)).1.1 this ?_
      have hz : supp 2 ∩ supp s = {1} := by
        rw [he2, hes, hl1]
        ext x
        simp
        omega
      rw [pairing, hz, if_pos (by rw [hes, hl1]; simp; omega), card_singleton]
      rfl
    · exact hsmallrun i h1 h2 (hrun i (by omega) h2)

/-- **Greene, Propositions 8.6 and 8.7.** -/
theorem isBreakableShape_one {g : ℕ} (hg : In g) (hmin : ∀ x, x < g → ¬ In x) :
    IsBreakableShape₁ supp 1 n ∨ IsBreakableShape₂ supp 1 n := by
  have hsmall : ∀ x, 1 ≤ x → x < 1 → supp x = {x - 1} := fun x h1 h2 => by omega
  obtain ⟨s, a, rfl, hs2, hgP, htg, hes, ha, hrun, hseg⟩ := G.first_inside_one hg hmin
  obtain ⟨hgo, -, -⟩ := G.of_inside _ hg
  have hgn : s + 1 ≤ n := hgo.2.1
  have hgP' : supp (s + 1) = insert (s + 1 - 1) (range 1) := by
    rw [hgP, Nat.add_sub_cancel, range_one]
    exact Finset.pair_comm _ _
  have hso : Other 1 n s := ⟨by omega, by omega, by omega⟩
  have hsI : ¬ In s := hmin s (by omega)
  have hts : Adj 1 s ∧ tightPairing supp 1 s = if a = 0 then 1 else -1 := by
    have hv : tightPairing supp 1 s = if a = 0 then 1 else -1 := by
      rw [tightPairing_Ico hes (by omega)]
      split_ifs <;> omega
    exact ⟨(G.adj_tight s hso hsI).1.2 (by rw [hv]; split_ifs <;> omega), hv⟩
  have htg2 : tightPairing supp 1 (s + 1) = 2 := by
    rcases (G.of_inside _ hg).2.2 with ⟨-, e⟩ | ⟨e, -⟩
    · rw [e, hgP, card_pair (by omega)]
      rfl
    · exact absurd htg e
  have hsg : pairing supp s (s + 1) = if a = 0 then 0 else -1 := by
    have : supp s ∩ supp (s + 1) = if a = 0 then {0} else ∅ := by
      rw [hes, hgP]
      ext x
      split_ifs <;> simp <;> omega
    rw [pairing, this, if_pos (show s ∈ supp (s + 1) by rw [hgP]; simp)]
    split_ifs <;> simp
  -- the vectors inside the tight interval
  have hIn : ∀ x, In x → x = s + 1 ∨
      (x = s + 2 ∧ s = 2 ∧ supp x = {0, s + 1} ∧ Adj 1 x ∧ tightPairing supp 1 x = 2) := by
    intro x hx
    rcases Nat.lt_trichotomy x (s + 1) with h | h | h
    · exact absurd hx (hmin x h)
    · exact Or.inl h
    obtain ⟨e, hsx, -⟩ := G.eq_succ_of_inside hsmall hg hgP' htg hx h
    rw [Nat.sub_self] at hsx
    have htx : Adj 1 x :=
      ((G.inside_cases hsmall hx).2.resolve_right fun h => by omega).2
    have hvx : tightPairing supp 1 x = 2 := by
      rcases (G.of_inside _ hx).2.2 with ⟨-, e'⟩ | ⟨e', -⟩
      · rw [e', hsx, card_pair (by omega)]
        rfl
      · exact absurd htx e'
    refine Or.inr ⟨e, ?_, hsx, htx, hvx⟩
    by_contra hne
    have hxo := (G.of_inside x hx).1
    have he2 := hrun 2 le_rfl (by omega)
    have h2o : Other 1 n 2 := ⟨by omega, by omega, by omega⟩
    have a1 : Adj 1 2 := G.adj_first h2o le_rfl (by rw [he2]; simp)
      (fun y hy => by rw [he2, mem_singleton] at hy; omega)
      (fun _ => G.not_inside_of_small he2)
    rcases G.no_claw 1 2 (s + 1) x (by omega) (by omega) (by omega) a1 htg htx with h' | h' | h'
    · refine (G.adj_pairing h2o hgo (by omega)).1.1 h' ?_
      rw [pairing, he2, hgP, if_neg (by simp; omega),
        disjoint_iff_inter_eq_empty.1 (by simp; omega), card_empty]
      rfl
    · refine (G.adj_pairing h2o hxo (by omega)).1.1 h' ?_
      rw [pairing, he2, hsx, if_neg (by simp; omega),
        disjoint_iff_inter_eq_empty.1 (by simp; omega), card_empty]
      rfl
    · exact G.not_adj_ends _ _ hg hx htg htx h'
  obtain ⟨top, htop, htop', hbig, hhead⟩ : ∃ top, (s + 1 = top ∨ s + 1 + 1 = top) ∧ In top ∧
      (In (s + 2) → top = s + 2) ∧
      ((top = s + 1 ∧ ¬ In (s + 2)) ∨
        (top = s + 2 ∧ s = 2 ∧ supp (s + 2) = {0, s + 1})) := by
    by_cases h : In (s + 2)
    · refine ⟨s + 2, Or.inr rfl, h, fun _ => rfl, Or.inr ⟨rfl, ?_⟩⟩
      rcases hIn _ h with e | ⟨-, e, e', -⟩
      · omega
      · exact ⟨e, e'⟩
    · exact ⟨s + 1, Or.inl rfl, hg, fun e => absurd e h, Or.inl ⟨rfl, h⟩⟩
  have honly : ∀ x, In x → x = s + 1 ∨ x = top := fun x hx => by
    rcases hIn x hx with e | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr (by rw [hbig (e ▸ hx), e])
  obtain ⟨k, hk, htail⟩ :
      ∃ k, (k = s ∨ (k + 1 = s ∧ a = 1 ∧ ¬ In (s + 2))) ∧ HasTail supp n k top := by
    refine G.exists_tail hsmall (K := fun k => k = s ∨ (k + 1 = s ∧ a = 1 ∧ ¬ In (s + 2)))
      (k₀ := s) (Or.inl rfl) htop hg htop' honly hseg ?_ ?_
    · intro j k hj hjo hlk hmem hgap hkI
      have hjI : ¬ In j := fun h => by rcases honly j h with e | e <;> omega
      have hjn := hjo.2.1
      obtain ⟨-, hmn, -⟩ := G.eq_Ico_or_gap hjo
      set l := firstSupport supp j
      have hlm : l ∈ supp j := hmem (mem_Ico.2 ⟨le_rfl, by omega⟩)
      have hkm : k ∈ supp j := hmem (mem_Ico.2 ⟨hlk, by omega⟩)
      have hko := (G.of_inside _ hkI).1
      have hk' : k + 1 ≤ top := by rcases honly _ hkI with e | e <;> omega
      have htk : Adj 1 (k + 1) ∧ tightPairing supp 1 (k + 1) = 2 ∧ supp (k + 1) = {0, k} := by
        rcases hIn _ hkI with e | ⟨e, -, e1, e2, e3⟩
        · obtain rfl : k = s := by omega
          exact ⟨htg, htg2, hgP⟩
        · obtain rfl : k = s + 1 := by omega
          exact ⟨e2, e3, e1⟩
      obtain ⟨htk1, htk2, hsk⟩ := htk
      obtain ⟨hadj, h1, h2⟩ := G.adj_pairing hko hjo (by omega)
      rw [pairing, if_neg hgap, sub_zero] at h1 h2 hadj
      have hone : 1 ≤ (supp (k + 1) ∩ supp j).card :=
        card_pos.2 ⟨k, mem_inter.2 ⟨by rw [hsk]; simp, hkm⟩⟩
      have hl : 1 ≤ l := Nat.pos_of_ne_zero fun e => by
        have hsub : ({0, k} : Finset ℕ) ⊆ supp (k + 1) ∩ supp j := by
          rw [hsk]
          refine subset_inter (subset_refl _) fun x hx => ?_
          rcases mem_insert.1 hx with rfl | hx
          · exact e ▸ hlm
          · rw [mem_singleton.1 hx]
            exact hkm
        have := card_le_card hsub
        have hk0 : k ≠ 0 := by rcases hIn _ hkI with e' | ⟨e', -⟩ <;> omega
        rw [card_pair (Ne.symm hk0)] at this
        omega
      have hlj : Adj j l := G.symm _ _ (G.adj_first hjo hl hlm hmn fun _ => hjI)
      have hkj : Adj j (k + 1) := G.symm _ _ (hadj.2 (by omega))
      obtain ⟨hlk', hpos⟩ := G.pair_pos_of_chain hlj hkj (by omega)
        (G.chain_avoid hsmall (by omega) hl (by omega) (by omega) (by omega) hjn)
      by_cases hl1 : l = 1
      · -- a negative triangle
        have htj : tightPairing supp 1 j = -1 := by
          have h0 : supp j ∩ range 1 = ∅ := by
            ext z
            simp only [mem_inter, mem_range, notMem_empty, iff_false, not_and]
            intro hz
            have := hmn z hz
            omega
          rw [tightPairing, h0, if_neg (fun h => by have := hmn 0 h; omega),
            if_pos (Or.inr (hl1 ▸ hlm))]
          rfl
        rw [hl1, pair_self_left, htk2, pair_comm (i := j) (j := 1) (by omega), pair_self_left,
          htj, pair_of_lt hko.2.2 hjo.2.2 (by omega), pairing, if_neg hgap, sub_zero,
          show (supp (k + 1) ∩ supp j).card = 1 by omega] at hpos
        push_cast at hpos
      have hlo : Other 1 n l := ⟨hl, by omega, hl1⟩
      have hv := (G.adj_pairing hlo hko (by omega)).1.1 hlk'
      rcases Nat.lt_or_ge l s with hls | hls
      · -- `v_l` has norm two
        refine hv ?_
        have hel := hrun l (by omega) hls
        have hks : s ≤ k := by rcases hIn _ hkI with e | ⟨e, -⟩ <;> omega
        rw [pairing, hel, hsk, if_neg (by simp; omega),
          disjoint_iff_inter_eq_empty.1 (by simp; omega), card_empty]
        rfl
      rcases (by omega : l = s ∨ s < l) with e | hsl
      · rw [e] at hv hlj hlk' hlm
        rcases hIn _ hkI with e' | ⟨e', -⟩
        · obtain rfl : k = s := by omega
          rw [hsg] at hv
          have ha0 : a ≠ 0 := fun h => hv (if_pos h)
          have := G.adj_of_chain (k + 1) 1 j (G.symm _ _ htg) (G.symm _ _ hkj) (by omega)
            ((Chain.single (P := fun x => x ≠ k + 1) hts.1 (by omega) (by omega)).trans
              (.single (G.symm _ _ hlj) (by omega) (by omega)))
          refine (G.adj_tight j hjo hjI).1.1 this ?_
          have h0 : supp j ∩ range 1 = ∅ := by
            ext z
            simp only [mem_inter, mem_range, notMem_empty, iff_false, not_and]
            intro hz
            have := hmn z hz
            omega
          rw [tightPairing, h0, if_neg (fun h => by have := hmn 0 h; omega),
            if_neg (not_or.2 ⟨by omega, fun h => by have := hmn 1 h; omega⟩), card_empty]
          rfl
        · obtain rfl : k = s + 1 := by omega
          -- `v_2` and `v_4`
          have hz : supp s ∩ supp (s + 1 + 1) = if a = 0 then {0} else ∅ := by
            rw [hes, hsk]
            ext x
            split_ifs <;> simp <;> omega
          have hsnot : s ∉ supp (s + 1 + 1) := by rw [hsk]; simp; omega
          rw [pairing, hz, if_neg hsnot] at hv
          have ha0 : a = 0 := by
            by_contra h
            rw [if_neg h, card_empty] at hv
            exact hv rfl
          have hsj : supp s ∩ supp j = ∅ := by
            ext z
            simp only [mem_inter, notMem_empty, iff_false, not_and]
            intro hz hzj
            have := hmn z hzj
            rw [hes, mem_Ico] at hz
            omega
          rw [e, pair_comm (i := j) (j := s) (by omega),
            pair_of_lt (i := s) (j := j) hso.2.2 hjo.2.2 (by omega),
            pair_of_lt (i := s) (j := s + 1 + 1) hso.2.2 hko.2.2 (by omega),
            pair_of_lt (i := s + 1 + 1) (j := j) hko.2.2 hjo.2.2 (by omega),
            pairing, hsj, if_pos hlm, card_empty, pairing, hz, if_pos ha0, if_neg hsnot,
            card_singleton, pairing, if_neg hgap, sub_zero, sub_zero,
            show (supp (s + 1 + 1) ∩ supp j).card = 1 by omega] at hpos
          push_cast at hpos
      · -- `l = g`
        rcases hIn _ hkI with e' | ⟨e', -⟩
        · omega
        obtain rfl : k = s + 1 := by omega
        have hl' : l = s + 1 := by omega
        rw [hl'] at hv
        refine hv ?_
        have hz : supp (s + 1) ∩ supp (s + 1 + 1) = {0} := by
          rw [hgP, hsk]
          ext x
          simp
        rw [pairing, hz, if_pos (by rw [hsk]; simp), card_singleton]
        rfl
    · intro j l hj hjo hej hlj hlg
      have hjI : ¬ In j := fun h => by rcases honly j h with e | e <;> omega
      have hjn := hjo.2.1
      obtain ⟨htj, t1, t2⟩ : (Adj 1 j ↔ tightPairing supp 1 j ≠ 0) ∧
          -1 ≤ tightPairing supp 1 j ∧ tightPairing supp 1 j ≤ 1 :=
        ⟨(G.adj_tight j hjo hjI).1, abs_le.1 (G.adj_tight j hjo hjI).2⟩
      rw [tightPairing_Ico hej (by omega)] at htj t1 t2
      obtain ⟨hgj, -, -⟩ := G.adj_pairing hgo hjo (by omega)
      have hpg : pairing supp (s + 1) j = if l = 0 then 1 else 0 := by
        have : supp (s + 1) ∩ supp j = if l = 0 then {0, s} else {s} := by
          rw [hej, hgP]
          ext x
          split_ifs <;> simp <;> omega
        rw [pairing, this, if_pos (show s + 1 ∈ supp j by rw [hej, mem_Ico]; omega)]
        split_ifs <;> simp [card_pair (show 0 ≠ s by omega)]
      rw [hpg] at hgj
      obtain ⟨hsj, s1, s2⟩ := G.adj_pairing hso hjo (by omega)
      rw [pairing_Ico hes hej (by omega)] at hsj s1 s2
      rcases Nat.eq_zero_or_pos l with hl0 | hl0
      · -- `0` in the support
        exfalso
        have a1 : Adj 1 j := htj.2 (by split_ifs <;> omega)
        have a2 : Adj (s + 1) j := hgj.2 (by rw [if_pos hl0]; omega)
        rcases ha with rfl | ⟨rfl, rfl⟩
        · by_cases hs : s = 2
          · subst hs
            have a3 : Adj (2 + 1) 2 := G.symm _ _ ((G.adj_pairing hso hgo (by omega)).1.2 (by
              rw [hsg]; decide))
            have := G.adj_of_chain (2 + 1) 2 j a3 a2 (by omega)
              ((Chain.single (P := fun x => x ≠ 2 + 1) (G.symm _ _ hts.1) (by omega) (by omega)).trans
                (.single a1 (by omega) (by omega)))
            refine hsj.1 this ?_
            split_ifs <;> omega
          · have a3 : Adj s j := hsj.2 (by split_ifs <;> omega)
            have hpos := G.pair_triangle 1 s j hts.1 a1 a3
            rw [pair_self_left, hts.2, pair_of_lt hso.2.2 hjo.2.2 (by omega),
              pairing_Ico hes hej (by omega), pair_comm (i := j) (j := 1) (by omega),
              pair_self_left, tightPairing_Ico hej (by omega), if_neg one_ne_zero] at hpos
            have hs3 : s = 3 := by split_ifs at s2 <;> omega
            subst hs3 hl0
            rw [show (3 - max 1 0 : ℕ) = 2 by omega, show (min j 1 - 0 : ℕ) = 1 by omega] at hpos
            split_ifs at s2 hpos <;> omega
        · have a3 : Adj 2 j := hsj.2 (by split_ifs <;> omega)
          have := G.adj_of_chain 1 2 (2 + 1) hts.1 htg (by omega)
            ((Chain.single (P := fun x => x ≠ 1) a3 (by omega) (by omega)).trans
              (.single (G.symm _ _ a2) (by omega) (by omega)))
          refine (G.adj_pairing hso hgo (by omega)).1.1 this ?_
          rw [hsg, if_pos rfl]
      refine ⟨?_, hl0⟩
      by_cases hls : l = s
      · exact Or.inl hls
      right
      have a1 : Adj l j := G.adj_first hjo hl0 (hej ▸ mem_Ico.2 ⟨le_rfl, by omega⟩)
        (fun x hx => by rw [hej, mem_Ico] at hx; exact hx.1) fun _ => hjI
      rcases ha with rfl | ⟨rfl, rfl⟩
      · by_cases hl1 : l = 1
        · subst hl1
          have hs : s = 2 := by
            by_contra hs
            have a3 : Adj s j := hsj.2 (by split_ifs <;> omega)
            have a4 : Adj s (s + 1) := (G.adj_pairing hso hgo (by omega)).1.2 (by
              rw [hsg]; decide)
            have := G.adj_of_chain s (s + 1) j a4 a3 (by omega)
              ((Chain.single (P := fun x => x ≠ s) (G.symm _ _ htg) (by omega) (by omega)).trans
                (.single a1 (by omega) (by omega)))
            exact hgj.1 this (if_neg one_ne_zero)
          refine ⟨hs.symm, rfl, fun hI => ?_⟩
          obtain ⟨-, -, hsx, htx, -⟩ := (hIn _ hI).resolve_left (by omega)
          have hxo := (G.of_inside _ hI).1
          have htopj : s + 2 < j := by have := hbig hI; omega
          rcases G.no_claw 1 (s + 1) (s + 2) j (by omega) (by omega) (by omega) htg htx a1
            with h | h | h
          · exact G.not_adj_ends _ _ hg hI htg htx h
          · exact hgj.1 h (if_neg one_ne_zero)
          · refine (G.adj_pairing hxo hjo htopj).1.1 h ?_
            have hz : supp (s + 2) ∩ supp j = {s + 1} := by
              rw [hsx, hej]
              ext x
              simp
              omega
            rw [pairing, hz, if_pos (by rw [hej, mem_Ico]; omega), card_singleton]
            rfl
        · have hls' : l + 1 = s := by
            by_contra hne
            have a3 : Adj s j := hsj.2 (by split_ifs <;> omega)
            have hlo : Other 1 n l := ⟨hl0, by omega, hl1⟩
            have := G.adj_of_chain j l s (G.symm _ _ a1) (G.symm _ _ a3) (by omega)
              (G.chain_avoid hsmall (by omega) hl0 (by omega) (by omega) (by omega) hjn)
            refine (G.adj_pairing hlo hso (by omega)).1.1 this ?_
            rw [pairing, hrun l (by omega) (by omega), hes, if_pos (mem_Ico.2 ⟨hl0, by omega⟩),
              inter_eq_left.2 (singleton_subset_iff.2 (mem_Ico.2 ⟨by omega, by omega⟩)),
              card_singleton]
            rfl
          refine ⟨hls', rfl, fun hI => ?_⟩
          obtain ⟨-, hs, -⟩ := (hIn _ hI).resolve_left (by omega)
          omega
      · exfalso
        obtain rfl : l = 1 := by omega
        rcases G.no_claw 1 2 (2 + 1) j (by omega) (by omega) (by omega) hts.1 htg a1 with h | h | h
        · exact (G.adj_pairing hso hgo (by omega)).1.1 h (hsg.trans (if_pos rfl))
        · refine hsj.1 h ?_
          split_ifs <;> omega
        · exact hgj.1 h (if_neg one_ne_zero)
  rcases ha with rfl | ⟨rfl, rfl⟩
  · refine Or.inr ⟨s, rfl, hs2, hgn, hrun, hes, hgP, ?_⟩
    rcases hhead with ⟨rfl, hnI⟩ | ⟨rfl, rfl, e⟩
    · rcases hk with rfl | ⟨e, -⟩
      · exact Or.inl htail
      · exact Or.inr (Or.inl (by rwa [show s - 1 = k by omega]))
    · obtain rfl : k = 2 := hk.resolve_right fun h => h.2.2 htop'
      exact Or.inr (Or.inr ⟨rfl, (G.of_inside _ htop').1.2.1, e, htail⟩)
  · obtain rfl : k = 2 := hk.resolve_right fun h => by omega
    refine Or.inl ⟨rfl, hgn, ?_, hgP, ?_⟩
    · rw [hes]
      rfl
    rcases hhead with ⟨rfl, -⟩ | ⟨rfl, -, e⟩
    · exact Or.inl htail
    · exact Or.inr ⟨(G.of_inside _ htop').1.2.1, e, htail⟩

end IsTightGraph

end Greene.Tight
