/-
The loops of two plaquettes do not cross at a node.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Passages
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Check
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Frame.Check
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Frame.Signs
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Frame.Visits

/-!
# Two loops do not cross at a node

In every lattice the loops of two different plaquettes can be drawn without crossing at a node
that both pass: some orders on the corners go with the orders on the middles of the edges.

## Main results

* `FurtherTheory.WalkerWang.exists_disjoint_visitLoop`: such orders exist.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang SignTable FurtherTheory.WalkerWang.Frame

variable {S : HalfSpaceLattice}

/-- Different directions of the frame have different ranks. -/
theorem dirRank_injective : ∀ d d' : Dir, dirRank d = dirRank d' → d = d' := by decide

/-- A corner can be written from its lower direction. -/
theorem exists_sorted {miss : Option Dir} {q : ℕ} {U W : Dir}
    (h : (U, W) ∈ cornersAt miss q) :
    ∃ C ∈ sortedCornersAt miss q, C = (U, W) ∨ C = (W, U) := by
  have hmem := h
  simp only [cornersAt, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.and_eq_true,
    decide_eq_true_eq, Nat.ble_eq] at hmem
  obtain ⟨-, ⟨⟨⟨hU, hW⟩, hne⟩, h1⟩, h2⟩ := hmem
  rcases Nat.lt_trichotomy (dirRank U) (dirRank W) with hl | hl | hl
  · exact ⟨(U, W), List.mem_filter.2 ⟨h, Nat.ble_eq_true_of_le hl⟩, Or.inl rfl⟩
  · exact absurd (congrArg Prod.fst (dirRank_injective U W hl)) hne
  · refine ⟨(W, U), List.mem_filter.2 ⟨?_, Nat.ble_eq_true_of_le hl⟩, Or.inr rfl⟩
    simp only [cornersAt, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.and_eq_true,
      decide_eq_true_eq, Nat.ble_eq, min_comm (nodeIndex miss W), max_comm (nodeIndex miss W)]
    exact ⟨⟨W, nodup_dirs.2 W, U, nodup_dirs.2 U, rfl⟩, ⟨⟨⟨hW, hU⟩, Ne.symm hne⟩, h1⟩, h2⟩

/-- The vector of a corner has no preferred side. -/
theorem nodeVector_swap (U W : Dir) :
    nodeVector (Sum.inr (W, U)) = nodeVector (Sum.inr (U, W)) := by
  simp only [nodeVector, Prod.mk.injEq]
  exact ⟨trivial, add_comm _ _, add_comm _ _, add_comm _ _⟩

/-- The number of a pair of passages does not depend on the directions of the passages. -/
theorem passageNumber_swap (a b c d : ℕ) :
    passageNumber b a c d = passageNumber a b c d ∧
      passageNumber a b d c = passageNumber a b c d := by
  simp only [passageNumber, min_comm a b, max_comm a b, min_comm c d, max_comm c d, and_self]

/-- The passages read off the number of a pair. -/
theorem decode_passageNumber : ∀ a b c d : Fin 3,
    Fin.ofNat 3 (passageNumber a b c d) = min a b ∧
      Fin.ofNat 3 (passageNumber a b c d / 3) = max a b ∧
      Fin.ofNat 3 (passageNumber a b c d / 9) = min c d ∧
      Fin.ofNat 3 (passageNumber a b c d / 27) = max c d := by
  decide

/-- **The signs at a node of two loops pass the test of the table.** -/
theorem isGood_visit {P Q : Plaquette} (hPQ : P ≠ Q) (i : Fin (loopLength S P))
    (j : Fin (loopLength S Q)) (h : (visit S P i).node = (visit S Q j).node) :
    isGood (vectorCode (visitVectors S (visit S P i).node (visit S P i).inward
        (visit S Q j).inward))
      (min (visitSlot S P i 0) (visitSlot S P i 1)) (max (visitSlot S P i 0) (visitSlot S P i 1))
      (min (visitSlot S Q j 0) (visitSlot S Q j 1))
      (max (visitSlot S Q j 0) (visitSlot S Q j 1)) = true := by
  obtain ⟨U, W, hC, hm, hb, hf, hP⟩ := exists_corner S P i
  obtain ⟨U', W', hC', hm', hb', hf', hQ⟩ := exists_corner S Q j
  rw [← h] at hC' hb' hf' hQ
  set x := (visit S P i).node with hx
  set miss := missing S x.1 with hmiss
  -- the ends of the node in the frame
  obtain ⟨e0, he0⟩ := endMap_surjective S (ccwEnd S x 0)
  obtain ⟨e1, he1⟩ := endMap_surjective S (ccwEnd S x 1)
  obtain ⟨e2, he2⟩ := endMap_surjective S (ccwEnd S x 2)
  set E : End × End × End := (e0, e1, e2) with hE
  obtain ⟨s0, s1, s2, sc, sl, sn⟩ := ccwEnd_spec S x
  have hEmem : E ∈ numberings miss x.2.1 := by
    have hm : ∀ e, endMap S e ∈ S.ends x → e ∈ allEnds.filter (isEnd miss x.2.1) := fun e he =>
      List.mem_filter.2 ⟨by
        rcases e with ⟨k, b⟩ | b
        · fin_cases k <;> cases b <;> simp [allEnds, dirs]
        · cases b <;> simp [allEnds], (mem_ends_endMap x e).1 he⟩
    simp only [numberings, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ← leaves_endMap S, hE]
    have hi := ccwEnd_injective S x
    refine ⟨⟨e0, List.mem_filter.1 (hm _ (he0 ▸ s0)), e1, List.mem_filter.1 (hm _ (he1 ▸ s1)),
      e2, List.mem_filter.1 (hm _ (he2 ▸ s2)), rfl⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rintro rfl
      exact hi.ne (by decide : (0 : Fin 3) ≠ 1) (he0.symm.trans he1)
    · rintro rfl
      exact hi.ne (by decide : (0 : Fin 3) ≠ 2) (he0.symm.trans he2)
    · rintro rfl
      exact hi.ne (by decide : (1 : Fin 3) ≠ 2) (he1.symm.trans he2)
    · rw [he1, he2]; exact sl
    · rw [he0, he1]; exact sn
  have hslot : ∀ e, (slotOf S x (endMap S e) : ℕ) = slotIn E e := by
    intro e
    have hi := endMap_injective S
    simp only [slotOf, slotIn, hE, ← he0, ← he1, hi.eq_iff, Bool.cond_eq_ite, decide_eq_true_eq]
    split_ifs <;> rfl
  -- the corners from their lower directions
  obtain ⟨C, hCs, hCeq⟩ := exists_sorted hC
  obtain ⟨C', hCs', hCeq'⟩ := exists_sorted hC'
  have hne : C' ≠ C := by
    rintro rfl
    refine hPQ ?_
    rw [← hP, ← hQ]
    rcases hCeq with e | e <;> rcases hCeq' with e' | e' <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e'.symm.trans e) <;>
      first
        | rfl
        | exact cornerPlaquette_swap _ _ _
  have hax : ∀ {C : Dir × Dir}, C ∈ sortedCornersAt miss x.2.1 → C.1.1 ≠ C.2.1 := fun hC => by
    have := (List.mem_filter.1 hC).1
    simp only [cornersAt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2.1.1.2
  -- the test of the vertex
  have hcheck : checkPair miss x.2.1 E C C' = true := by
    have h0 := checkVertex_eq_true miss
    simp only [checkVertex, List.all_eq_true, List.mem_range] at h0
    have hq : x.2.1 < nodeNumber miss := by
      rw [hmiss, nodeNumber_missing]
      exact x.2.isLt
    have := h0 x.2.1 hq E hEmem C hCs C' hCs'
    simpa [hne] using this
  simp only [checkPair, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.or_eq_true] at hcheck
  obtain ⟨⟨hsigns, hform₁⟩, hpairs⟩ := hcheck
  have he : signCode (orientation S) ∈ [1, 2] := by
    have := orientation_ne_zero S
    unfold signCode
    split_ifs with hp hn <;> simp
    exact this (le_antisymm (not_lt.1 hp) (not_lt.1 hn))
  have hs : signCode (axisLength S 0 + axisLength S 1 - axisLength S 2) ∈ [0, 1, 2] := by
    unfold signCode
    split_ifs <;> simp
  have hlist := hsigns _ he _ hs
  have hform := fun G hG => formSign_ne_three
    (axisLength S 0 + axisLength S 1 - axisLength S 2) (hform₁ G hG)
  -- the six vectors are those of the frame
  have hcor : ∀ {C : Dir × Dir} {U W : Dir}, C = (U, W) ∨ C = (W, U) →
      nodeVector (Sum.inr C) = nodeVector (Sum.inr (U, W)) := by
    rintro C U W (rfl | rfl)
    exacts [rfl, nodeVector_swap U W]
  have hV : visitVectors S x (visit S P i).inward (visit S Q j).inward =
      nodeSpace S (nodeVectors E C C') := by
    funext k
    match k with
    | 0 => exact (congrArg S.endVec he0.symm).trans (endVec_endMap S e0)
    | 1 => exact (congrArg S.endVec he1.symm).trans (endVec_endMap S e1)
    | 2 => exact (congrArg S.endVec he2.symm).trans (endVec_endMap S e2)
    | 3 => exact hm.trans (congrArg (place S) (hcor hCeq).symm)
    | 4 => exact hm'.trans (congrArg (place S) (hcor hCeq').symm)
    | n + 5 => simp [visitVectors, nodeSpace]
  have hccw : ccw (vectorCode (nodeSpace S (nodeVectors E C C'))) 0 1 2 = true := by
    classical
    rw [← hV, ccw_vectorCode (S := S) _ (by simp [visitVectors]) (by decide) (by decide)
      (by decide)]
    simpa [visitVectors] using sc
  have hmem := vectorCode_mem E C C' (hax hCs) (hax hCs') hform hpairs hccw
  -- the entry of the table
  simp only [isListed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hlist
  obtain ⟨e, hgrp, ⟨hec, hep⟩, r, hr, hreq⟩ := hlist
  have hent : e ∈ configurations := by
    rw [List.getD_eq_getElem?_getD] at hgrp
    cases hg : configurationGroups[groupNumber (formsCode (signCode (orientation S))
        (signCode (axisLength S 0 + axisLength S 1 - axisLength S 2))
        (forms (nodeVectors E C C'))) (oppositeMask (nodeVectors E C C') innerPairs)]? with
    | none =>
      rw [hg] at hgrp
      exact absurd hgrp List.not_mem_nil
    | some g =>
      rw [hg] at hgrp
      exact List.mem_flatten.2 ⟨g, List.mem_of_getElem? hg, hgrp⟩
  rw [← hec, ← hep] at hmem
  have hgood := checkEntry_of_mem hent
  simp only [checkEntry, List.all_eq_true] at hgood
  have hg := hgood _ hmem r hr
  have hnum : r = passageNumber (visitSlot S P i 0) (visitSlot S P i 1) (visitSlot S Q j 0)
      (visitSlot S Q j 1) := by
    have a0 : (visitSlot S P i 0 : ℕ) = slotIn E (endToward miss x.2.1 U) := by
      rw [← hslot, ← hb]; rfl
    have a1 : (visitSlot S P i 1 : ℕ) = slotIn E (endToward miss x.2.1 W) := by
      rw [← hslot, ← hf]; rfl
    have b0 : (visitSlot S Q j 0 : ℕ) = slotIn E (endToward miss x.2.1 U') := by
      rw [← hslot, ← hb']; simp only [visitSlot, ← h]; rfl
    have b1 : (visitSlot S Q j 1 : ℕ) = slotIn E (endToward miss x.2.1 W') := by
      rw [← hslot, ← hf']; simp only [visitSlot, ← h]; rfl
    rw [hreq, a0, a1, b0, b1]
    rcases hCeq with rfl | rfl <;> rcases hCeq' with rfl | rfl <;>
      simp only [passageNumber_swap]
  obtain ⟨d0, d1, d2, d3⟩ := decode_passageNumber (visitSlot S P i 0) (visitSlot S P i 1)
    (visitSlot S Q j 0) (visitSlot S Q j 1)
  rw [hnum, d0, d1, d2, d3, ← hV] at hg
  exact hg

/-- A passage with its ends in increasing order is the given one or its reverse. -/
theorem passage_sorted {Z M : ℕ} {a b : Fin 3}
    (h : passage Z (max a b) (min a b) M = backwards (passage Z (min a b) (max a b) M)) :
    passage Z a b M = passage Z (min a b) (max a b) M ∨
      passage Z a b M = backwards (passage Z (min a b) (max a b) M) := by
  rcases le_total a b with hab | hab
  · exact Or.inl (by rw [min_eq_left hab, max_eq_right hab])
  · rw [min_eq_right hab, max_eq_left hab] at h ⊢
    exact Or.inr h

/-- **Two loops can be drawn without crossing at a node that both pass.** -/
theorem exists_disjoint_visitLoop {P Q : Plaquette} (hPQ : P ≠ Q) (i : Fin (loopLength S P))
    (j : Fin (loopLength S Q)) (h : (visit S P i).node = (visit S Q j).node) :
    ∃ corner : Fin 3 → Bool, NodeLoop.Disjoint
      (nodeFirst S (visit S P i).node (visit S P i).inward (visit S Q j).inward corner)
      (visitLoop S P i) (visitLoop S Q j) := by
  have hg := isGood_visit hPQ i j h
  simp only [isGood, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hg
  obtain ⟨⟨⟨w, -, hw⟩, hP⟩, hQ⟩ := hg
  refine ⟨![w.1, w.2.1, w.2.2], disjoint_of_isDisjoint (first_eq_nodeFirst _ ▸ hw) ?_ ?_⟩
  · rw [← visitLoop_eq_passage (m := (visit S P i).inward) (m' := (visit S Q j).inward) P i 3 rfl
      (by decide) (by simp [visitVectors])]
    exact passage_sorted hP
  · rw [← visitLoop_eq_passage (m := (visit S P i).inward) (m' := (visit S Q j).inward) Q j 4 h.symm
      (by decide) (by simp [visitVectors])]
    exact passage_sorted hQ

end FurtherTheory.WalkerWang
