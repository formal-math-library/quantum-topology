/-
Colourings near a parallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelCycle
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceColouring

/-!
# Colourings near a parallel bigon

The pieces of the bigon and of the squares of its two crossings are local.  Each side of the bigon
carries one set of pigments, so, with what is outside fixed, a colouring is known from the pigment
of the right side, and that is known unless both crossings are thick.  A crossing can then be
smoothed exactly when its right strand goes straight on, and of two colourings that agree outside
at most one does not go straight on there.

* `GlFoam.DrawnDiagram.bigonLocal`: the local pieces.
* `GlFoam.DrawnDiagram.IsPieceColouring.side_left`,
  `GlFoam.DrawnDiagram.IsPieceColouring.side_right`: the sides carry one set each.
* `GlFoam.DrawnDiagram.IsParallelBigon.eq_of_eqOn`: the colouring is known from outside and the
  right side.
* `GlFoam.DrawnDiagram.IsParallelBigon.exists_straight`: a colouring that goes straight on.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ}

/-- The pieces of the bigon and of the squares of its crossings. -/
def bigonLocal (A B : Fin D.numCrossings) : Set D.Piece :=
  {x | (∃ j : Fin (D.bigonSize A), D.bigonPiece A B j = x) ∨
    ∃ c, (c = A ∨ c = B) ∧ ∃ l : Fin 8, (l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) ∧ x = .inr (c, l)}

/-- The right strand goes straight on at a crossing. -/
def IsStraightAt (c : Fin D.numCrossings) (κ : D.Piece → Finset (Fin N)) : Prop :=
  κ (.inr (c, 1)) = κ (.inr (c, 6))

variable {D} {A B c : Fin D.numCrossings} {r r' : D.State} {g g' : D.Piece → ℕ} {a : Fin N}
  {κ κ' : D.Piece → Finset (Fin N)}

open Classical in
/-- At the end of a segment the pigments that come are those that go. -/
theorem IsPieceColouring.eq_of_meet (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning r g)
    {x y : D.Piece} {e : Fin D.numEdges} (hx : D.pieceThickness r x ≠ 0)
    (hy : D.pieceThickness r y ≠ 0) (hxe : D.pieceHead x = D.head e)
    (hye : D.pieceTail y = D.head e) : κ x = κ y := by
  have absent : ∀ (i : Fin N) {z : D.Piece}, D.pieceThickness r z = 0 → i ∉ κ z := fun i z hz => by
    simp [hκ.eq_empty (hg.vanish z hz)]
  ext i
  have h := hκ.flow (D.head e) i
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  rw [Finset.sum_eq_single x (fun z _ hz => ?_) (by simp),
    Finset.sum_eq_single y (fun z _ hz => ?_) (by simp)] at h
  · rw [if_pos hxe, if_pos hye, mul_one, mul_one] at h
    split_ifs at h <;> simp_all
  · by_cases hr : D.pieceThickness r z = 0
    · simp [absent i hr]
    · rw [if_neg fun hz' => hz (D.eq_of_pieceTail_eq r hr hy hz' hye), mul_zero]
  · by_cases hr : D.pieceThickness r z = 0
    · simp [absent i hr]
    · rw [if_neg fun hz' => hz (D.eq_of_pieceHead_eq r hr hx hz' hxe), mul_zero]

open Classical in
/-- A colouring is conserved at the points inside the quadrilaterals. -/
theorem IsPieceColouring.conservation (hκ : D.IsPieceColouring g κ) (c : Fin D.numCrossings)
    (i : Fin N) {k : Fin 8} (hk : 4 ≤ k) :
    ∑ l, (if i ∈ κ (.inr (c, l)) then (1 : ℤ) else 0) *
      ((if ladderTarget l = k then 1 else 0) - if ladderSource l = k then 1 else 0) = 0 := by
  refine Eq.trans ?_ (hκ.flow (D.node c k) i)
  refine Fintype.sum_of_injective (fun l => (Sum.inr (c, l) : D.Piece))
    (fun a b e => by simpa using e) _ _ (fun x hx => ?_) fun l => ?_
  · have hne : ¬ (D.pieceTail x = D.node c k ∨ D.pieceHead x = D.node c k) := fun e => by
      obtain ⟨l, rfl, -⟩ := D.exists_ladder_of_end hk e
      exact hx ⟨l, rfl⟩
    rw [not_or] at hne
    simp [hne.1, hne.2]
  · simp only [pieceHead, pieceTail, Sum.elim_inr, (D.node_injective c).eq_iff]

open Classical in
/-- The four equations of a crossing. -/
theorem IsPieceColouring.crossing (hκ : D.IsPieceColouring g κ) (c : Fin D.numCrossings)
    (i : Fin N) :
    let z : Fin 8 → ℤ := fun l => if i ∈ κ (.inr (c, l)) then 1 else 0
    z 0 + z 4 = z 2 ∧ z 1 = z 3 + z 4 ∧ z 2 = z 5 + z 7 ∧ z 3 + z 5 = z 6 := by
  intro z
  have h4 := hκ.conservation c i (k := 4) le_rfl
  have h5 := hκ.conservation c i (k := 5) (by decide)
  have h7 := hκ.conservation c i (k := 7) (by decide)
  have h6 := hκ.conservation c i (k := 6) (by decide)
  simp [Fin.sum_univ_eight, ladderSource, ladderTarget] at h4 h5 h6 h7
  have neg : ∀ (P : Prop) [Decidable P],
      (if P then (-1 : ℤ) else 0) = -(if P then 1 else 0) := fun P _ => by split_ifs <;> simp
  simp only [neg] at h4 h5 h6 h7
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [z] <;> linarith

/-- A smoothed crossing is straight. -/
theorem IsPieceColouring.straight (hκ : D.IsPieceColouring g κ)
    (h4 : g (.inr (c, 4)) = 0) (h5 : g (.inr (c, 5)) = 0) :
    D.IsStraightAt c κ ∧ κ (.inr (c, 0)) = κ (.inr (c, 7)) ∧ κ (.inr (c, 2)) = κ (.inr (c, 0)) ∧
      κ (.inr (c, 3)) = κ (.inr (c, 1)) := by
  refine ⟨Finset.ext fun i => ?_, Finset.ext fun i => ?_, Finset.ext fun i => ?_,
    Finset.ext fun i => ?_⟩ <;> (
    have e4 : i ∉ κ (.inr (c, 4)) := by simp [hκ.eq_empty h4]
    have e5 : i ∉ κ (.inr (c, 5)) := by simp [hκ.eq_empty h5]
    have h := hκ.crossing c i
    simp only [e4, e5, if_false, add_zero, zero_add] at h
    split_ifs at h <;> simp_all)

/-- At a thick crossing the strands part. -/
theorem IsPieceColouring.disjoint (hκ : D.IsPieceColouring g κ)
    (h3 : g (.inr (c, 3)) = 0) :
    Disjoint (κ (.inr (c, 0))) (κ (.inr (c, 1))) ∧
      Disjoint (κ (.inr (c, 6))) (κ (.inr (c, 7))) ∧
      κ (.inr (c, 4)) = κ (.inr (c, 1)) ∧ κ (.inr (c, 5)) = κ (.inr (c, 6)) ∧
      κ (.inr (c, 2)) = κ (.inr (c, 0)) ∪ κ (.inr (c, 1)) ∧
      κ (.inr (c, 2)) = κ (.inr (c, 6)) ∪ κ (.inr (c, 7)) := by
  simp only [Finset.disjoint_left, Finset.ext_iff, Finset.mem_union, ← forall_and]
  intro i
  have e3 : i ∉ κ (.inr (c, 3)) := by simp [hκ.eq_empty h3]
  have h := hκ.crossing c i
  simp only [e3, if_false, zero_add] at h
  split_ifs at h <;> simp_all

/-- The pieces of the sides are present in every resolution. -/
theorem thickness_side (hD : ∀ e, D.colour e = 1) (r : D.State) {j : ℕ}
    (h₂ : j ≠ D.arcLength (A, false) + 2)
    (hj : j ≤ D.arcLength (A, false) + D.arcLength (A, true) + 4) :
    D.pieceThickness r (D.bigonPiece A B j) = 1 := by
  have plain : ∀ x k, 1 ≤ k → k ≤ D.arcLength x →
      D.pieceThickness r (.inl (D.succEdge^[k] (D.strand x))) = 1 := fun x k hk hk' => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [pieceThickness, Sum.elim_inl,
      if_pos (D.isPlain_iterate (x := x) (k := m) (by omega)), hD]
  unfold bigonPiece
  split_ifs <;> first
    | exact plain _ _ (by omega) (by omega)
    | omega
    | simp [pieceThickness, ladderLabel, leftColour, rightColour, hD]

/-- The left side carries one set of pigments. -/
theorem IsPieceColouring.side_left (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning r g)
    (hD : ∀ e, D.colour e = 1) (h : D.IsParallelBigon A B) :
    ∀ {j : ℕ}, j ≤ D.arcLength (A, false) + 1 →
      κ (D.bigonPiece A B j) = κ (.inr (A, 7)) := by
  intro j hj
  induction j with
  | zero => simp [bigonPiece]
  | succ j ih =>
    have e₀ := h.ends ⟨j, by simp only [bigonSize]; omega⟩
    have e₁ := h.ends ⟨j + 1, by simp only [bigonSize]; omega⟩
    rw [if_pos (show j ≤ _ by omega)] at e₀
    rw [if_pos (show j + 1 ≤ _ by omega)] at e₁
    obtain ⟨e, he⟩ : ∃ e, D.bigonPoint A B (j + 1) = D.head e := by
      simp only [bigonPoint, if_neg (Nat.succ_ne_zero j), if_pos hj]
      exact ⟨_, rfl⟩
    rw [← ih (by omega)]
    refine (hκ.eq_of_meet hg (by simp [thickness_side (A := A) hD r (show j ≠ D.arcLength (A, false) + 2 by omega) (by omega)])
      (by simp [thickness_side (A := A) hD r (show j + 1 ≠ D.arcLength (A, false) + 2 by omega) (by omega)]) ?_
      (e₁.1.trans he)).symm
    rw [e₀.2, bigonCycle, val_succ_bigon (show j < _ by omega)]
    exact he

/-- The right side carries one set of pigments. -/
theorem IsPieceColouring.side_right (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning r g)
    (hD : ∀ e, D.colour e = 1) (h : D.IsParallelBigon A B) {j : ℕ}
    (hj : D.arcLength (A, false) + 3 ≤ j)
    (hj' : j ≤ D.arcLength (A, false) + D.arcLength (A, true) + 4) :
    κ (D.bigonPiece A B j) = κ (.inr (A, 6)) := by
  induction hn : D.arcLength (A, false) + D.arcLength (A, true) + 4 - j generalizing j with
  | zero =>
    obtain rfl : j = D.arcLength (A, false) + D.arcLength (A, true) + 4 := by omega
    simp only [bigonPiece]
    repeat rw [if_neg (by omega)]
    simp
  | succ n ih =>
    have e₀ := h.ends ⟨j, by simp only [bigonSize]; omega⟩
    have e₁ := h.ends ⟨j + 1, by simp only [bigonSize]; omega⟩
    rw [if_neg (show ¬j ≤ _ by omega)] at e₀
    rw [if_neg (show ¬j + 1 ≤ _ by omega)] at e₁
    obtain ⟨e, he⟩ : ∃ e, D.bigonPoint A B (j + 1) = D.head e := by
      simp only [bigonPoint]
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)]
      exact ⟨_, rfl⟩
    rw [← ih (j := j + 1) (by omega) (by omega) (by omega)]
    refine (hκ.eq_of_meet hg (by simp [thickness_side (A := A) hD r (show j + 1 ≠ D.arcLength (A, false) + 2 by omega) (by omega)])
      (by simp [thickness_side (A := A) hD r (show j ≠ D.arcLength (A, false) + 2 by omega) (by omega)]) (e₁.2.trans he) ?_).symm
    rw [e₀.1, bigonCycle, val_succ_bigon (show j < _ by omega)]
    exact he

/-- The sides at the two crossings. -/
theorem IsParallelBigon.side_ends (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hg : D.IsThinning r g) (hκ : D.IsPieceColouring g κ) :
    κ (.inr (B, 0)) = κ (.inr (A, 7)) ∧ κ (.inr (B, 1)) = κ (.inr (A, 6)) := by
  refine ⟨Eq.trans ?_ (hκ.side_left hg hD h le_rfl),
    Eq.trans ?_ (hκ.side_right hg hD h le_rfl (by omega))⟩ <;> simp [bigonPiece]

/-- Outside pieces of the crossings. -/
theorem IsParallelBigon.not_mem_local (h : D.IsParallelBigon A B) :
    .inr (A, 0) ∉ D.bigonLocal A B ∧ .inr (A, 1) ∉ D.bigonLocal A B ∧
      .inr (B, 6) ∉ D.bigonLocal A B ∧ .inr (B, 7) ∉ D.bigonLocal A B := by
  have := h.ne
  have := h.ne.symm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    rintro (⟨j, hj⟩ | ⟨c, -, l, hl, e⟩)
    · unfold bigonPiece at hj
      split_ifs at hj <;> simp_all
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      revert hl
      decide)

/-- **The colouring is known from outside and the right side.** -/
theorem IsParallelBigon.eq_of_eqOn (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hg : D.IsThinning r g)
    (hshape : ∀ c, (c = A ∨ c = B) →
      g (.inr (c, 3)) = 0 ∨ (g (.inr (c, 4)) = 0 ∧ g (.inr (c, 5)) = 0))
    (hκ : D.IsPieceColouring g κ) (hκ' : D.IsPieceColouring g κ')
    (he : ∀ x ∉ D.bigonLocal A B, κ x = κ' x) (h6 : κ (.inr (A, 6)) = κ' (.inr (A, 6))) :
    κ = κ' := by
  obtain ⟨a0, a1, b6, b7⟩ := h.not_mem_local
  -- a crossing from three of its ends
  have solve : ∀ c, (c = A ∨ c = B) → κ (.inr (c, 0)) = κ' (.inr (c, 0)) →
      κ (.inr (c, 1)) = κ' (.inr (c, 1)) → κ (.inr (c, 6)) = κ' (.inr (c, 6)) →
      ∀ l, κ (.inr (c, l)) = κ' (.inr (c, l)) := by
    intro c hc e0 e1 e6 l
    rcases hshape c hc with z | ⟨z, z'⟩
    · obtain ⟨-, d, p4, p5, p2, p2'⟩ := hκ.disjoint z
      obtain ⟨-, d', q4, q5, q2, q2'⟩ := hκ'.disjoint z
      have e2 : κ (.inr (c, 2)) = κ' (.inr (c, 2)) := by rw [p2, q2, e0, e1]
      have e7 : κ (.inr (c, 7)) = κ' (.inr (c, 7)) := by
        rw [← Finset.union_sdiff_cancel_left d, ← Finset.union_sdiff_cancel_left d', ← p2', ← q2',
          e2, e6]
      fin_cases l
      exacts [e0, e1, e2, (hκ.eq_empty z).trans (hκ'.eq_empty z).symm, p4.trans (e1.trans q4.symm),
        p5.trans (e6.trans q5.symm), e6, e7]
    · obtain ⟨-, p7, p2, p3⟩ := hκ.straight z z'
      obtain ⟨-, q7, q2, q3⟩ := hκ'.straight z z'
      fin_cases l
      exacts [e0, e1, p2.trans (e0.trans q2.symm), p3.trans (e1.trans q3.symm),
        (hκ.eq_empty z).trans (hκ'.eq_empty z).symm, (hκ.eq_empty z').trans (hκ'.eq_empty z').symm,
        e6, p7.symm.trans (e0.trans q7)]
  have hA := solve A (.inl rfl) (he _ a0) (he _ a1) h6
  have hs := h.side_ends hD hg hκ
  have hs' := h.side_ends hD hg hκ'
  have hB := solve B (.inr rfl) (by rw [hs.1, hs'.1, hA 7]) (by rw [hs.2, hs'.2, h6])
    (he _ b6)
  funext x
  by_cases hx : x ∈ D.bigonLocal A B
  · rcases hx with ⟨⟨j, hj⟩, rfl⟩ | ⟨c, rfl | rfl, l, -, rfl⟩
    · have hj' : j < D.arcLength (A, false) + D.arcLength (A, true) + 5 + 1 := hj
      by_cases h1 : j ≤ D.arcLength (A, false) + 1
      · rw [hκ.side_left hg hD h h1, hκ'.side_left hg hD h h1, hA 7]
      by_cases h2 : j = D.arcLength (A, false) + 2
      · subst h2
        simp only [bigonPiece]
        repeat rw [if_neg (by omega)]
        simpa using hB 4
      by_cases h3 : j ≤ D.arcLength (A, false) + D.arcLength (A, true) + 4
      · rw [hκ.side_right hg hD h (by omega) h3, hκ'.side_right hg hD h (by omega) h3, h6]
      simp only [bigonPiece]
      repeat rw [if_neg (by omega)]
      exact hA 5
    · exact hA l
    · exact hB l
  · exact he x hx

/-- The thicknesses at a crossing of an uncoloured diagram. -/
theorem pieceThickness_smooth (hD : ∀ e, D.colour e = 1) (hc : (r c : ℕ) = 0) (i : Fin 8) :
    D.pieceThickness r (.inr (c, i)) = ![1, 1, 1, 1, 0, 0, 1, 1] i := by
  fin_cases i <;> simp [pieceThickness, ladderLabel, leftColour, rightColour, rung, hD, hc]

/-- The pigment of the right side of a smoothed bigon. -/
theorem IsParallelBigon.right_of_smooth (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hκ : D.IsPieceColouring (D.pieceThickness r) κ) :
    ((r A : ℕ) = 0 → κ (.inr (A, 6)) = κ (.inr (A, 1))) ∧
      ((r B : ℕ) = 0 → κ (.inr (A, 6)) = κ (.inr (B, 6))) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · exact (hκ.straight (by simp [pieceThickness_smooth hD hc])
      (by simp [pieceThickness_smooth hD hc])).1.symm
  · rw [← (h.side_ends hD (D.isThinning_pieceThickness r) hκ).2]
    exact (hκ.straight (by simp [pieceThickness_smooth hD hc])
      (by simp [pieceThickness_smooth hD hc])).1

/-- A pigment change between resolutions that differ at one crossing of the bigon keeps what is
outside. -/
theorem eqOn_of_step (hcc : c = A ∨ c = B) (hne : ∀ d, d ≠ c → r' d = r d)
    (hD : ∀ e, D.colour e = 1) (hs : D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ κ')
    {x : D.Piece} (hx : x ∉ D.bigonLocal A B) : κ' x = κ x := by
  refine hs.eq_of_eq (by_contra fun h => hx (Or.inr ⟨c, hcc, ?_⟩))
  obtain ⟨l, rfl⟩ := D.exists_inr_of_thickness_ne hne h
  refine ⟨l, ?_, rfl⟩
  revert h
  fin_cases l <;> simp [pieceThickness, ladderLabel, leftColour, rightColour, hD]

/-- A straight crossing with parted ends becomes thick. -/
theorem exists_thicken (hD : ∀ e, D.colour e = 1) (hne : ∀ d, d ≠ c → r' d = r d)
    (hc : (r c : ℕ) = 0) (hc' : (r' c : ℕ) = 1) (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hd : Disjoint (κ (.inr (c, 0))) (κ (.inr (c, 1)))) :
    ∃ a κ', D.IsPieceColouring (D.pieceThickness r') κ' ∧
      D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ κ' := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hκ.card (.inr (c, 1))).trans
    (pieceThickness_smooth hD hc 1))
  obtain ⟨-, -, h2, h3⟩ := hκ.straight (c := c) (by simp [pieceThickness_smooth hD hc])
    (by simp [pieceThickness_smooth hD hc])
  refine ⟨a, exists_pigmentChange (D.isThinning_pieceThickness r) (D.isThinning_pieceThickness r')
    hκ a fun x => ?_⟩
  by_cases hx : D.pieceThickness r' x = D.pieceThickness r x
  · exact .inl hx
  obtain ⟨l, rfl⟩ := D.exists_inr_of_thickness_ne hne hx
  simp only [pieceThickness_smooth hD hc, pieceThickness_crossing hD hc']
  have e4 := hκ.eq_empty (x := .inr (c, 4)) (by simp [pieceThickness_smooth hD hc])
  have e5 := hκ.eq_empty (x := .inr (c, 5)) (by simp [pieceThickness_smooth hD hc])
  have hna : a ∉ κ (.inr (c, 0)) :=
    Finset.disjoint_right.1 hd (ha ▸ Finset.mem_singleton_self a)
  fin_cases l <;> simp [h2, h3, e4, e5, hna, ha]

/-- A thick crossing at which the right strand goes straight on becomes smooth. -/
theorem exists_smoothen (hD : ∀ e, D.colour e = 1) (hne : ∀ d, d ≠ c → r' d = r d)
    (hc : (r c : ℕ) = 1) (hc' : (r' c : ℕ) = 0) (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hs : D.IsStraightAt c κ) :
    ∃ a κ', D.IsPieceColouring (D.pieceThickness r') κ' ∧
      D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ κ' := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hκ.card (.inr (c, 1))).trans
    (pieceThickness_crossing hD hc 1))
  obtain ⟨-, -, h4, h5, h2, -⟩ := hκ.disjoint (c := c) (by simp [pieceThickness_crossing hD hc])
  refine ⟨a, exists_pigmentChange (D.isThinning_pieceThickness r) (D.isThinning_pieceThickness r')
    hκ a fun x => ?_⟩
  by_cases hx : D.pieceThickness r' x = D.pieceThickness r x
  · exact .inl hx
  obtain ⟨l, rfl⟩ := D.exists_inr_of_thickness_ne hne hx
  simp only [pieceThickness_smooth hD hc', pieceThickness_crossing hD hc]
  have e3 := hκ.eq_empty (x := .inr (c, 3)) (by simp [pieceThickness_crossing hD hc])
  have e5 : κ (.inr (c, 5)) = {a} := by rw [h5, ← hs, ha]
  fin_cases l <;> simp [h2, h4, e3, e5, ha]

/-- The flow round the cycle is its sign on the sides. -/
theorem IsParallelBigon.bigonTurn_bigonPiece (h : D.IsParallelBigon A B)
    (j : Fin (D.bigonSize A)) : D.bigonTurn A B (D.bigonPiece A B j) = D.bigonTurnSign A j := by
  classical
  rw [bigonTurn, Finset.sum_eq_single j (fun k _ hk => if_neg fun e => hk (h.bigonPiece_injective e))
    (by simp), if_pos rfl]

/-- The pigments along the two sides of a bigon between thick crossings. -/
theorem IsParallelBigon.side_thick (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hg : D.IsThinning r g) (hA : g (.inr (A, 3)) = 0) (hB : g (.inr (B, 3)) = 0)
    (hκ : D.IsPieceColouring g κ) (j : Fin (D.bigonSize A)) :
    κ (D.bigonPiece A B j) =
      if j.val ≤ D.arcLength (A, false) + 1 then κ (.inr (A, 7)) else κ (.inr (A, 6)) := by
  obtain ⟨j, hj⟩ := j
  have hj' : j < D.arcLength (A, false) + D.arcLength (A, true) + 5 + 1 := hj
  show κ (D.bigonPiece A B j) = if j ≤ _ then _ else _
  by_cases h1 : j ≤ D.arcLength (A, false) + 1
  · rw [if_pos h1, hκ.side_left hg hD h h1]
  rw [if_neg h1]
  by_cases h2 : j = D.arcLength (A, false) + 2
  · subst h2
    simp only [bigonPiece]
    repeat rw [if_neg (by omega)]
    simpa using ((hκ.disjoint hB).2.2.1.trans (h.side_ends hD hg hκ).2)
  by_cases h3 : j ≤ D.arcLength (A, false) + D.arcLength (A, true) + 4
  · exact hκ.side_right hg hD h (by omega) h3
  simp only [bigonPiece]
  repeat rw [if_neg (by omega)]
  exact (hκ.disjoint hA).2.2.2.1

/-- **The bigon collapses.** -/
theorem IsParallelBigon.exists_collapse (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (hκ : D.IsPieceColouring (D.pieceThickness r) κ) :
    ∃ a κ', κ (.inr (A, 6)) = {a} ∧ D.IsPieceColouring (D.collapsedThickness A B r) κ' ∧
      D.IsPigmentChange a (D.pieceThickness r) (D.collapsedThickness A B r) κ κ' := by
  have h3 : ∀ c, (r c : ℕ) = 1 → D.pieceThickness r (.inr (c, 3)) = 0 := fun c hc => by
    simp [pieceThickness_crossing hD hc]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hκ.card (.inr (A, 6))).trans
    (pieceThickness_crossing hD hA 6))
  obtain ⟨κ', h', hs⟩ := exists_pigmentChange (D.isThinning_pieceThickness r)
    (h.isThinning_collapsed hD hA hB) hκ a fun x => by
    have e := h.collapsedThickness_eq hD hA hB x (r := r)
    by_cases hx : ∃ j : Fin (D.bigonSize A), D.bigonPiece A B j = x
    · obtain ⟨j, rfl⟩ := hx
      have t := h.thickness_bigonPiece hD hA hB j
      have k := h.side_thick hD (D.isThinning_pieceThickness r) (h3 A hA) (h3 B hB) hκ j
      rw [h.bigonTurn_bigonPiece j, bigonTurnSign] at e
      split_ifs at e k with hj
      · refine .inr (.inl ⟨by omega, ?_⟩)
        rw [k]
        exact Finset.disjoint_left.1 (hκ.disjoint (h3 A hA)).2.1 (ha ▸ Finset.mem_singleton_self a)
      · exact .inr (.inr ⟨by omega, by simp [k, ha]⟩)
    · simp only [not_exists] at hx
      rw [bigonTurn, Finset.sum_eq_zero fun j _ => if_neg (hx j)] at e
      exact .inl (by omega)
  exact ⟨a, κ', ha, h', hs⟩

/-- **A collapsed bigon opens** at either pigment of its edge. -/
theorem IsParallelBigon.exists_open (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (hκ : D.IsPieceColouring (D.collapsedThickness A B r) κ) (ha : a ∈ κ (.inr (A, 7))) :
    ∃ κ', D.IsPieceColouring (D.pieceThickness r) κ' ∧ κ' (.inr (A, 6)) = {a} ∧
      D.IsPigmentChange a (D.collapsedThickness A B r) (D.pieceThickness r) κ κ' := by
  have hT := h.isThinning_collapsed hD hA hB
  have h3 : ∀ c, (r c : ℕ) = 1 → D.collapsedThickness A B r (.inr (c, 3)) = 0 := fun c hc =>
    hT.vanish _ (by simp [pieceThickness_crossing hD hc])
  have key : ∀ j : Fin (D.bigonSize A), j.val ≤ D.arcLength (A, false) + 1 ∧
      D.collapsedThickness A B r (D.bigonPiece A B j) = 2 ∧ a ∈ κ (D.bigonPiece A B j) ∨
      ¬ j.val ≤ D.arcLength (A, false) + 1 ∧
      D.collapsedThickness A B r (D.bigonPiece A B j) = 0 ∧ κ (D.bigonPiece A B j) = ∅ := by
    intro j
    have e := h.collapsedThickness_eq hD hA hB (r := r) (D.bigonPiece A B j)
    rw [h.bigonTurn_bigonPiece j, bigonTurnSign, h.thickness_bigonPiece hD hA hB j] at e
    by_cases hj : j.val ≤ D.arcLength (A, false) + 1
    · rw [if_pos hj] at e
      refine .inl ⟨hj, by omega, ?_⟩
      rw [h.side_thick hD hT (h3 A hA) (h3 B hB) hκ j, if_pos hj]
      exact ha
    · rw [if_neg hj] at e
      exact .inr ⟨hj, by omega, hκ.eq_empty (by omega)⟩
  obtain ⟨κ', h', hs⟩ := exists_pigmentChange hT (D.isThinning_pieceThickness r) hκ a fun x => by
    by_cases hx : ∃ j : Fin (D.bigonSize A), D.bigonPiece A B j = x
    · obtain ⟨j, rfl⟩ := hx
      have t := h.thickness_bigonPiece hD hA hB j
      rcases key j with ⟨-, e, k⟩ | ⟨-, e, k⟩
      · exact .inr (.inr ⟨by omega, k⟩)
      · exact .inr (.inl ⟨by omega, by simp [k]⟩)
    · simp only [not_exists] at hx
      have e := h.collapsedThickness_eq hD hA hB x (r := r)
      rw [bigonTurn, Finset.sum_eq_zero fun j _ => if_neg (hx j)] at e
      exact .inl (by omega)
  refine ⟨κ', h', ?_, hs⟩
  have hj : D.bigonPiece A B (D.arcLength (A, false) + D.arcLength (A, true) + 4) =
      .inr (A, 6) := by
    simp only [bigonPiece]
    repeat rw [if_neg (by omega)]
    simp
  rcases key ⟨D.arcLength (A, false) + D.arcLength (A, true) + 4,
    by simp only [bigonSize]; omega⟩ with ⟨e, -⟩ | ⟨-, e, k⟩
  · simp only at e
    omega
  · rw [show D.bigonPiece A B (Fin.val ⟨D.arcLength (A, false) + D.arcLength (A, true) + 4, _⟩) =
      .inr (A, 6) from hj] at e k
    rw [(hs.of_succ (by rw [e, pieceThickness_crossing hD hA]; rfl)).2, k, insert_empty_eq]

/-- Changes round the bigon keep what is outside. -/
theorem IsParallelBigon.eqOn_of_collapse (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (hs : D.IsPigmentChange a (D.pieceThickness r) (D.collapsedThickness A B r) κ κ')
    {x : D.Piece} (hx : x ∉ D.bigonLocal A B) : κ' x = κ x := by
  classical
  refine hs.eq_of_eq ?_
  have e := h.collapsedThickness_eq hD hA hB x (r := r)
  rw [bigonTurn, Finset.sum_eq_zero fun j _ => if_neg fun he => hx (.inl ⟨j, he⟩)] at e
  omega

/-- At both crossings the straight pigment is one of the two that come into the bigon. -/
theorem IsParallelBigon.straight_subset (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (hκ : D.IsPieceColouring (D.pieceThickness r) κ) :
    κ (.inr (A, 6)) ⊆ κ (.inr (A, 0)) ∪ κ (.inr (A, 1)) ∧
      κ (.inr (B, 6)) ⊆ κ (.inr (A, 0)) ∪ κ (.inr (A, 1)) ∧
      κ (.inr (A, 6)) ∪ κ (.inr (A, 7)) = κ (.inr (A, 0)) ∪ κ (.inr (A, 1)) := by
  obtain ⟨-, -, -, -, a2, a2'⟩ := hκ.disjoint (c := A) (by simp [pieceThickness_crossing hD hA])
  obtain ⟨-, -, -, -, b2, b2'⟩ := hκ.disjoint (c := B) (by simp [pieceThickness_crossing hD hB])
  obtain ⟨e0, e1⟩ := h.side_ends hD (D.isThinning_pieceThickness r) hκ
  rw [← a2, a2']
  refine ⟨Finset.subset_union_left, ?_, rfl⟩
  rw [Finset.union_comm, ← e0, ← e1, ← b2, b2']
  exact Finset.subset_union_left

/-- The right side at a crossing where it goes straight on. -/
theorem IsParallelBigon.right_of_straight (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hg : D.IsThinning r g) (hκ : D.IsPieceColouring g κ) (hcc : c = A ∨ c = B) :
    D.IsStraightAt c κ ↔
      κ (.inr (A, 6)) = κ (if c = A then .inr (A, 1) else .inr (B, 6)) := by
  rcases hcc with rfl | rfl
  · rw [if_pos rfl]
    exact eq_comm
  · rw [if_neg h.ne.symm, IsStraightAt, (h.side_ends hD hg hκ).2]

/-- **A straight colouring.**  Some colouring that agrees outside goes straight on at a given
crossing. -/
theorem IsParallelBigon.exists_straight (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) (hcc : c = A ∨ c = B)
    (hκ : D.IsPieceColouring (D.pieceThickness r) κ) :
    ∃ κ', D.IsPieceColouring (D.pieceThickness r) κ' ∧ (∀ x ∉ D.bigonLocal A B, κ x = κ' x) ∧
      D.IsStraightAt c κ' := by
  classical
  obtain ⟨a, κT, ha, hκT, hs⟩ := h.exists_collapse hD hA hB hκ
  obtain ⟨s6, sB, s2⟩ := h.straight_subset hD hA hB hκ
  set t : D.Piece := if c = A then .inr (A, 1) else .inr (B, 6) with ht
  have ht' : t ∉ D.bigonLocal A B := by
    obtain ⟨-, a1, b6, -⟩ := h.not_mem_local
    rw [ht]
    split_ifs <;> assumption
  obtain ⟨b, hb⟩ : ∃ b, κ t = {b} := by
    refine Finset.card_eq_one.1 ((hκ.card t).trans ?_)
    rw [ht]
    split_ifs <;> rw [pieceThickness_crossing hD ‹_›] <;> rfl
  have hb7 : b ∈ κT (.inr (A, 7)) := by
    have hA7 : D.bigonPiece A B 0 = .inr (A, 7) := by simp [bigonPiece]
    have e := h.collapsedThickness_eq hD hA hB (r := r) (D.bigonPiece A B 0)
    rw [show D.bigonPiece A B 0 = D.bigonPiece A B (⟨0, by simp only [bigonSize]; omega⟩ :
      Fin (D.bigonSize A)).val from rfl, h.bigonTurn_bigonPiece, bigonTurnSign,
      h.thickness_bigonPiece hD hA hB, if_pos (Nat.zero_le _)] at e
    rw [show D.bigonPiece A B (Fin.val (⟨0, _⟩ : Fin (D.bigonSize A))) = .inr (A, 7) from hA7] at e
    rw [(hs.of_succ (x := .inr (A, 7)) (by rw [pieceThickness_crossing hD hA]; simp; omega)).2,
      Finset.insert_eq, ← ha, s2]
    have hsub : κ t ⊆ κ (.inr (A, 0)) ∪ κ (.inr (A, 1)) := by
      rw [ht]
      split_ifs
      exacts [Finset.subset_union_right, sB]
    exact hsub (hb ▸ Finset.mem_singleton_self b)
  obtain ⟨κ', hκ', h6, hs'⟩ := h.exists_open hD hA hB hκT hb7
  have hout : ∀ x ∉ D.bigonLocal A B, κ x = κ' x := fun x hx =>
    (h.eqOn_of_collapse hD hA hB hs hx).symm.trans (h.eqOn_of_collapse hD hA hB hs'.symm hx)
  refine ⟨κ', hκ', hout, (h.right_of_straight hD (D.isThinning_pieceThickness r) hκ' hcc).2 ?_⟩
  rw [h6, ← hb]
  exact hout t ht'

/-- **Two colourings that agree outside** are equal if both go straight on at a crossing, or
neither. -/
theorem IsParallelBigon.eq_of_straight (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) (hcc : c = A ∨ c = B)
    (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hκ' : D.IsPieceColouring (D.pieceThickness r) κ')
    (he : ∀ x ∉ D.bigonLocal A B, κ x = κ' x)
    (hs : D.IsStraightAt c κ ↔ D.IsStraightAt c κ') : κ = κ' := by
  classical
  obtain ⟨a0, a1, b6, -⟩ := h.not_mem_local
  refine h.eq_of_eqOn hD (D.isThinning_pieceThickness r) (fun d hd => .inl ?_) hκ hκ' he ?_
  · rcases hd with rfl | rfl <;> simp [pieceThickness_crossing hD, hA, hB]
  set t : D.Piece := if c = A then .inr (A, 1) else .inr (B, 6) with ht
  have et : κ t = κ' t := he t (by rw [ht]; split_ifs <;> assumption)
  rw [h.right_of_straight hD (D.isThinning_pieceThickness r) hκ hcc,
    h.right_of_straight hD (D.isThinning_pieceThickness r) hκ' hcc, ← ht, ← et] at hs
  by_cases hst : κ (.inr (A, 6)) = κ t
  · rw [hst, hs.1 hst]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((hκ.card (.inr (A, 6))).trans
    (pieceThickness_crossing hD hA 6))
  obtain ⟨p', hp'⟩ := Finset.card_eq_one.1 ((hκ'.card (.inr (A, 6))).trans
    (pieceThickness_crossing hD hA 6))
  obtain ⟨q, hq⟩ : ∃ q, κ t = {q} := by
    refine Finset.card_eq_one.1 ((hκ.card t).trans ?_)
    rw [ht]
    split_ifs <;> rw [pieceThickness_crossing hD ‹_›] <;> rfl
  obtain ⟨s, sB, -⟩ := h.straight_subset hD hA hB hκ
  obtain ⟨s', -, -⟩ := h.straight_subset hD hA hB hκ'
  rw [← he _ a0, ← he _ a1] at s'
  have hS : (κ (.inr (A, 0)) ∪ κ (.inr (A, 1))).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (by
      rw [hκ.card, hκ.card, pieceThickness_crossing hD hA, pieceThickness_crossing hD hA]
      rfl)
  have hqS : q ∈ κ (.inr (A, 0)) ∪ κ (.inr (A, 1)) := by
    have hsub : κ t ⊆ κ (.inr (A, 0)) ∪ κ (.inr (A, 1)) := by
      rw [ht]
      split_ifs
      exacts [Finset.subset_union_right, sB]
    exact hsub (hq ▸ Finset.mem_singleton_self q)
  have hpq : p ≠ q := fun e => hst (by rw [hp, hq, e])
  have hpq' : p' ≠ q := fun e => hst (hs.2 (by rw [hp', hq, e]))
  by_contra hne
  have hpp : p ≠ p' := fun e => hne (by rw [hp, hp', e])
  have h3 : ({p, p', q} : Finset (Fin N)) ⊆ κ (.inr (A, 0)) ∪ κ (.inr (A, 1)) := by
    rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨s (hp ▸ Finset.mem_singleton_self p), s' (hp' ▸ Finset.mem_singleton_self p'), hqS⟩
  have := (Finset.card_le_card h3).trans hS
  rw [Finset.card_eq_three.2 ⟨p, p', q, hpp, hpq, hpq', rfl⟩] at this
  omega

end DrawnDiagram

end GlFoam
