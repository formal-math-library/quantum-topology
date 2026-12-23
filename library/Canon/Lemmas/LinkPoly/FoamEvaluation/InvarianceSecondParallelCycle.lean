/-
The cycle round a parallel bigon and the web in which it has collapsed.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelCode
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepData

/-!
# The cycle round a parallel bigon

Where both crossings of a parallel bigon have their thick webs, the two sides of the bigon are a
digon between two thick edges.  Its points form a cycle that bounds on its right, whatever lies
inside: the two thick edges leave it outwards.  One unit of flow round the cycle takes the right
side away and doubles the left one, which gives a single thick edge.

* `GlFoam.DrawnDiagram.bigonPoint`, `GlFoam.DrawnDiagram.bigonPiece`: the cycle, its sides.
* `GlFoam.DrawnDiagram.collapsedThickness`: the thicknesses after the step round it.
* `GlFoam.DrawnDiagram.IsParallelBigon.isThinning_collapsed`: they give a web.
* `GlFoam.DrawnDiagram.IsParallelBigon.isCycleStep`: the two webs differ by a cycle step.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- A point along an arc: the end of its segment `k`. -/
noncomputable def arcPoint (x : Fin D.numCrossings × Bool) (k : ℕ) : ℝ × ℝ :=
  D.head (D.succEdge^[k] (D.strand x))

/-- Different places along arcs end at different points. -/
theorem arcPoint_inj {x y : Fin D.numCrossings × Bool} {k l : ℕ} (hk : k ≤ D.arcLength x)
    (hl : l ≤ D.arcLength y) (h : D.arcPoint x k = D.arcPoint y l) : x = y ∧ k = l := by
  have e := @D.arcSegment_injective ⟨x, k, Nat.lt_succ_of_le hk⟩ ⟨y, l, Nat.lt_succ_of_le hl⟩
    (D.head_injective h)
  exact ⟨congrArg Sigma.fst e, congrArg (fun p => p.2.val) e⟩

/-- A segment along an arc starts where the one before it ends. -/
theorem tail_iterate_succ (x : Fin D.numCrossings × Bool) (k : ℕ) :
    D.tail (D.succEdge^[k + 1] (D.strand x)) = D.arcPoint x k := by
  rw [Function.iterate_succ_apply', D.tail_succEdge]
  rfl

/-- An inner point of a crossing is not on an arc. -/
theorem arcPoint_ne_node (x : Fin D.numCrossings × Bool) (k : ℕ) (c : Fin D.numCrossings)
    {i : Fin 8} (hi : 4 ≤ i) : D.arcPoint x k ≠ D.node c i :=
  (D.inner_ne_end c hi _).2.symm

open Classical in
/-- Only one piece of a resolution ends at the end of a segment. -/
theorem eq_of_pieceHead_eq (r : D.State) {x y : D.Piece} {e : Fin D.numEdges}
    (hx : D.pieceThickness r x ≠ 0) (hy : D.pieceThickness r y ≠ 0)
    (hxe : D.pieceHead x = D.head e) (hye : D.pieceHead y = D.head e) : x = y := by
  by_contra hne
  have h := (D.endWeight_outside r (g := fun n => min n 1) rfl (p := D.head e)
    fun c k hk => (D.inner_ne_end c hk e).2).1
  rw [Finset.sum_eq_single e (fun e' _ h' => if_neg fun h'' => h' (D.head_injective h'')) (by simp),
    if_pos rfl, endWeight] at h
  have := Finset.add_le_sum (f := fun z => if D.pieceHead z = D.head e then
    min (D.pieceThickness r z) 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    (Finset.mem_univ y) hne
  rw [if_pos hxe, if_pos hye, h] at this
  omega

open Classical in
/-- Only one piece of a resolution starts at the end of a segment. -/
theorem eq_of_pieceTail_eq (r : D.State) {x y : D.Piece} {e : Fin D.numEdges}
    (hx : D.pieceThickness r x ≠ 0) (hy : D.pieceThickness r y ≠ 0)
    (hxe : D.pieceTail x = D.head e) (hye : D.pieceTail y = D.head e) : x = y := by
  by_contra hne
  have h := (D.endWeight_outside r (g := fun n => min n 1) rfl (p := D.head e)
    fun c k hk => (D.inner_ne_end c hk e).2).2
  obtain ⟨e₁, he₁, hu⟩ := D.existsUnique_next e
  rw [Finset.sum_eq_single e₁ (fun e' _ h' => if_neg fun h'' => h' (hu e' h'')) (by simp),
    if_pos he₁, endWeight] at h
  have := Finset.add_le_sum (f := fun z => if D.pieceTail z = D.head e then
    min (D.pieceThickness r z) 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    (Finset.mem_univ y) hne
  rw [if_pos hxe, if_pos hye, h] at this
  omega

/-- The number of points of the cycle round a bigon. -/
noncomputable abbrev bigonSize (A : Fin D.numCrossings) : ℕ :=
  D.arcLength (A, false) + D.arcLength (A, true) + 5 + 1

/-- The points of the cycle: the upper left inner point of the first crossing, the left side up,
the lower inner points of the last crossing, the right side down, the upper right inner point of
the first crossing. -/
noncomputable def bigonPoint (A B : Fin D.numCrossings) (j : ℕ) : ℝ × ℝ :=
  if j = 0 then D.node A 7
  else if j ≤ D.arcLength (A, false) + 1 then D.arcPoint (A, false) (j - 1)
  else if j = D.arcLength (A, false) + 2 then D.node B 4
  else if j = D.arcLength (A, false) + 3 then D.node B 5
  else if j ≤ D.arcLength (A, false) + D.arcLength (A, true) + 4 then
    D.arcPoint (A, true) (D.arcLength (A, false) + D.arcLength (A, true) + 4 - j)
  else D.node A 6

/-- The pieces along the sides of the cycle. -/
noncomputable def bigonPiece (A B : Fin D.numCrossings) (j : ℕ) : D.Piece :=
  if j = 0 then .inr (A, 7)
  else if j ≤ D.arcLength (A, false) then .inl (D.succEdge^[j] (D.strand (A, false)))
  else if j = D.arcLength (A, false) + 1 then .inr (B, 0)
  else if j = D.arcLength (A, false) + 2 then .inr (B, 4)
  else if j = D.arcLength (A, false) + 3 then .inr (B, 1)
  else if j ≤ D.arcLength (A, false) + D.arcLength (A, true) + 3 then
    .inl (D.succEdge^[D.arcLength (A, false) + D.arcLength (A, true) + 4 - j] (D.strand (A, true)))
  else if j = D.arcLength (A, false) + D.arcLength (A, true) + 4 then .inr (A, 6)
  else .inr (A, 5)

/-- The cycle. -/
noncomputable def bigonCycle (A B : Fin D.numCrossings) (j : Fin (D.bigonSize A)) : ℝ × ℝ :=
  D.bigonPoint A B j

/-- A side runs along the cycle on the left and against it on the right. -/
noncomputable def bigonTurnSign (A : Fin D.numCrossings) (j : ℕ) : ℤ :=
  if j ≤ D.arcLength (A, false) + 1 then 1 else -1

open Classical in
/-- The flow round the cycle, piece by piece. -/
noncomputable def bigonTurn (A B : Fin D.numCrossings) (x : D.Piece) : ℤ :=
  ∑ j : Fin (D.bigonSize A), if D.bigonPiece A B j = x then D.bigonTurnSign A j else 0

/-- The thicknesses after one unit of flow round the cycle. -/
noncomputable def collapsedThickness (A B : Fin D.numCrossings) (r : D.State) (x : D.Piece) : ℕ :=
  ((D.pieceThickness r x : ℤ) + D.bigonTurn A B x).toNat

variable {D} {A B : Fin D.numCrossings}

/-- The corners of a crossing as ends of arcs. -/
theorem IsParallelBigon.tail_strand (h : D.IsParallelBigon A B) (l : Bool) :
    D.tail (D.strand (B, !l)) = D.arcPoint (A, l) (D.arcLength (A, l)) := by
  rw [← h.arc l, D.strand_arcEnd, D.tail_iterate_succ]

/-- The place after a place that is not the last. -/
theorem val_succ_bigon {j : Fin (D.bigonSize A)}
    (hlt : j.val < D.arcLength (A, false) + D.arcLength (A, true) + 5) :
    (j + 1).val = j.val + 1 :=
  Fin.val_add_one_of_lt (Fin.lt_def.2 hlt)

/-- The place before a place that is not the first. -/
theorem val_pred_bigon {j : Fin (D.bigonSize A)} (hle : 1 ≤ j.val) :
    (j - 1).val = j.val - 1 := by
  rw [Fin.coe_sub_one, if_neg fun e => ?_]
  rw [e] at hle
  simp at hle

/-- The ends of a side of the cycle. -/
theorem IsParallelBigon.ends (h : D.IsParallelBigon A B) (j : Fin (D.bigonSize A)) :
    if j.val ≤ D.arcLength (A, false) + 1 then
      D.pieceTail (D.bigonPiece A B j) = D.bigonCycle A B j ∧
        D.pieceHead (D.bigonPiece A B j) = D.bigonCycle A B (j + 1)
    else
      D.pieceTail (D.bigonPiece A B j) = D.bigonCycle A B (j + 1) ∧
        D.pieceHead (D.bigonPiece A B j) = D.bigonCycle A B j := by
  obtain ⟨j, hj⟩ := j
  set L := D.arcLength (A, false) with hL
  set L' := D.arcLength (A, true) with hL'
  have hsz : j < L + L' + 5 + 1 := hj
  have hsucc : ∀ _ : j < L + L' + 5,
      D.bigonCycle A B (⟨j, hj⟩ + 1) = D.bigonPoint A B (j + 1) := fun hlt => by
    rw [bigonCycle, val_succ_bigon hlt]
  have hB0 : D.node B 0 = D.arcPoint (A, false) L := h.tail_strand false
  have hB1 : D.node B 1 = D.arcPoint (A, true) L' := h.tail_strand true
  show if j ≤ L + 1 then _ else _
  simp only [bigonCycle]
  by_cases h0 : j = 0
  · subst h0
    rw [if_pos (by omega), show D.bigonPoint A B (⟨0, hj⟩ + 1 : Fin _).val = _ from hsucc (by omega)]
    simp only [bigonPiece, bigonPoint, ← hL, ← hL', if_true, if_pos (show 0 + 1 ≤ L + 1 by omega),
      if_neg (show ¬0 + 1 = 0 by omega)]
    exact ⟨rfl, rfl⟩
  by_cases h1 : j ≤ L
  · rw [if_pos (by omega), show D.bigonPoint A B (⟨j, hj⟩ + 1 : Fin _).val = _ from hsucc (by omega)]
    simp only [bigonPiece, bigonPoint, ← hL, ← hL', if_neg h0, if_pos h1,
      if_pos (show j ≤ L + 1 by omega), if_pos (show j + 1 ≤ L + 1 by omega),
      if_neg (show ¬j + 1 = 0 by omega), show j + 1 - 1 = j from rfl]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact ⟨D.tail_iterate_succ _ _, rfl⟩
  by_cases h2 : j = L + 1
  · subst h2
    rw [if_pos le_rfl, show D.bigonPoint A B (⟨L + 1, hj⟩ + 1 : Fin _).val = _ from hsucc (by omega)]
    simp [bigonPiece, bigonPoint, ← hL, pieceTail, pieceHead, ladderSource, ladderTarget, hB0]
  have hgt : ¬ j ≤ L + 1 := by omega
  rw [if_neg hgt]
  by_cases h3 : j = L + 2
  · subst h3
    rw [show D.bigonPoint A B (⟨L + 2, hj⟩ + 1 : Fin _).val = _ from hsucc (by omega)]
    simp [bigonPiece, bigonPoint, ← hL, pieceTail, pieceHead, ladderSource, ladderTarget]
  by_cases h4 : j = L + 3
  · subst h4
    rw [show D.bigonPoint A B (⟨L + 3, hj⟩ + 1 : Fin _).val = _ from hsucc (by omega)]
    simp [bigonPiece, bigonPoint, ← hL, ← hL', pieceTail, pieceHead, ladderSource, ladderTarget,
      hB1]
  by_cases h5 : j ≤ L + L' + 3
  · rw [show D.bigonPoint A B (⟨j, hj⟩ + 1 : Fin _).val = _ from hsucc (by omega)]
    simp only [bigonPiece, bigonPoint, ← hL, ← hL', if_neg h0, if_neg h1, if_neg h2, if_neg h3,
      if_neg h4, if_pos h5, if_neg hgt, if_pos (show j ≤ L + L' + 4 by omega),
      if_neg (show ¬j + 1 = 0 by omega), if_neg (show ¬j + 1 ≤ L + 1 by omega),
      if_neg (show ¬j + 1 = L + 2 by omega), if_neg (show ¬j + 1 = L + 3 by omega),
      if_pos (show j + 1 ≤ L + L' + 4 by omega)]
    rw [show L + L' + 4 - j = L + L' + 4 - (j + 1) + 1 by omega]
    exact ⟨D.tail_iterate_succ _ _, rfl⟩
  by_cases h6 : j = L + L' + 4
  · subst h6
    rw [show D.bigonPoint A B (⟨L + L' + 4, hj⟩ + 1 : Fin _).val = _ from hsucc (by omega)]
    simp [bigonPiece, bigonPoint, ← hL, ← hL', pieceTail, pieceHead, ladderSource, ladderTarget,
      arcPoint, show ¬L + L' + 4 ≤ L by omega, show ¬L + L' + 4 = L + 1 by omega,
      show ¬L + L' + 4 = L + 2 by omega, show ¬L + L' + 4 = L + 3 by omega,
      show ¬L + L' + 4 + 1 ≤ L + 1 by omega,
      show ¬L + L' + 3 ≤ L by omega]
    rfl
  obtain rfl : j = L + L' + 5 := by omega
  have hlast : ((⟨L + L' + 5, hj⟩ + 1 : Fin (D.bigonSize A)) : ℕ) = 0 := by
    rw [Fin.val_add_one, if_pos (show (⟨L + L' + 5, hj⟩ : Fin (D.bigonSize A)) = Fin.last _ from Fin.ext rfl)]
  rw [hlast]
  simp [bigonPiece, bigonPoint, ← hL, ← hL', pieceTail, pieceHead, ladderSource, ladderTarget,
    show ¬L + L' + 5 ≤ L by omega, show ¬L + L' + 5 = L + 1 by omega,
    show ¬L + L' + 5 = L + 2 by omega, show ¬L + L' + 5 = L + 3 by omega,
    show ¬L + L' + 5 ≤ L + 1 by omega]

/-- The points of the cycle differ. -/
theorem bigonCycle_injective (A B : Fin D.numCrossings) :
    Function.Injective (D.bigonCycle A B) := by
  rintro ⟨j, hj⟩ ⟨k, hk⟩ he
  have hj' : j < D.arcLength (A, false) + D.arcLength (A, true) + 5 + 1 := hj
  have hk' : k < D.arcLength (A, false) + D.arcLength (A, true) + 5 + 1 := hk
  refine Fin.ext ?_
  simp only [bigonCycle, bigonPoint] at he ⊢
  split_ifs at he <;> first
    | omega
    | exact absurd he (D.arcPoint_ne_node _ _ _ (by decide))
    | exact absurd he.symm (D.arcPoint_ne_node _ _ _ (by decide))
    | exact absurd (D.inner_inj (by decide) he).2 (by decide)
    | (have e := D.arcPoint_inj (by omega) (by omega) he
       first
        | omega
        | exact absurd (congrArg Prod.snd e.1) (by simp))

/-- The sides are different pieces. -/
theorem IsParallelBigon.bigonPiece_injective (h : D.IsParallelBigon A B) :
    Function.Injective fun j : Fin (D.bigonSize A) => D.bigonPiece A B j := by
  intro j k he
  simp only at he
  have ej := h.ends j
  have ek := h.ends k
  rw [he] at ej
  have hn : (1 + 1 : Fin (D.bigonSize A)) ≠ 0 := by
    rw [ne_eq, Fin.ext_iff, Fin.val_add]
    simp [Nat.mod_eq_of_lt (show 2 < D.bigonSize A by simp only [bigonSize]; omega)]
  have cross : ∀ {u v : Fin (D.bigonSize A)}, D.bigonCycle A B u = D.bigonCycle A B (v + 1) →
      D.bigonCycle A B (u + 1) = D.bigonCycle A B v → False := fun {u v} e₁ e₂ => by
    have e₁' := (bigonCycle_injective A B) e₁
    have e₂' := (bigonCycle_injective A B) e₂
    rw [e₁', add_assoc, add_eq_left] at e₂'
    exact hn e₂'
  split_ifs at ej ek
  · exact (bigonCycle_injective A B) (ej.1.symm.trans ek.1)
  · exact (cross (ej.1.symm.trans ek.1) (ej.2.symm.trans ek.2)).elim
  · exact (cross (ej.2.symm.trans ek.2) (ej.1.symm.trans ek.1)).elim
  · exact (bigonCycle_injective A B) (ej.2.symm.trans ek.2)

/-- The thicknesses of the crossings of an uncoloured diagram. -/
theorem pieceThickness_crossing (hD : ∀ e, D.colour e = 1) {r : D.State} {c : Fin D.numCrossings}
    (hc : (r c : ℕ) = 1) (i : Fin 8) :
    D.pieceThickness r (.inr (c, i)) = ![1, 1, 2, 0, 1, 1, 1, 1] i := by
  fin_cases i <;> simp [pieceThickness, ladderLabel, leftColour, rightColour, rung, hD, hc]

/-- The sides have thickness one where both crossings have their thick webs. -/
theorem IsParallelBigon.thickness_bigonPiece (_h : D.IsParallelBigon A B)
    (hD : ∀ e, D.colour e = 1) {r : D.State} (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (j : Fin (D.bigonSize A)) : D.pieceThickness r (D.bigonPiece A B j) = 1 := by
  have plain : ∀ x k, 1 ≤ k → k ≤ D.arcLength x →
      D.pieceThickness r (.inl (D.succEdge^[k] (D.strand x))) = 1 := fun x k hk hk' => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [pieceThickness, Sum.elim_inl, if_pos (D.isPlain_iterate (x := x) (k := m) (by omega)), hD]
  have := j.isLt
  unfold bigonPiece
  split_ifs <;> first
    | exact plain _ _ (by omega) (by omega)
    | (rw [pieceThickness_crossing hD hA]; rfl)
    | (rw [pieceThickness_crossing hD hB]; rfl)

/-- A sum over the pieces weighted by the flow round the cycle is one over its sides. -/
theorem IsParallelBigon.sum_bigonTurn (w : D.Piece → ℤ) :
    ∑ x, D.bigonTurn A B x * w x =
      ∑ j : Fin (D.bigonSize A), D.bigonTurnSign A j * w (D.bigonPiece A B j) := by
  classical
  simp only [bigonTurn, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- After the step the thicknesses are those before it plus the flow. -/
theorem IsParallelBigon.collapsedThickness_eq (h : D.IsParallelBigon A B)
    (hD : ∀ e, D.colour e = 1) {r : D.State} (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (x : D.Piece) : (D.collapsedThickness A B r x : ℤ) =
      D.pieceThickness r x + D.bigonTurn A B x := by
  classical
  refine Int.toNat_of_nonneg ?_
  by_cases hx : ∃ j : Fin (D.bigonSize A), D.bigonPiece A B j = x
  · obtain ⟨j, rfl⟩ := hx
    rw [h.thickness_bigonPiece hD hA hB j, bigonTurn,
      Finset.sum_eq_single j (fun k _ hk => if_neg fun e => hk (h.bigonPiece_injective e)) (by simp),
      if_pos rfl, bigonTurnSign]
    split_ifs <;> simp
  · simp only [not_exists] at hx
    rw [bigonTurn, Finset.sum_eq_zero fun j _ => if_neg (hx j)]
    simp

/-- The collapsed thicknesses give a web. -/
theorem IsParallelBigon.isThinning_collapsed (h : D.IsParallelBigon A B)
    (hD : ∀ e, D.colour e = 1) {r : D.State} (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) :
    D.IsThinning r (D.collapsedThickness A B r) := by
  classical
  refine ⟨fun x hx => ?_, fun p => ?_⟩
  · have hne : ∀ j : Fin (D.bigonSize A), D.bigonPiece A B j ≠ x := fun j e => by
      have := h.thickness_bigonPiece hD hA hB j
      rw [e, hx] at this
      simp at this
    simp [collapsedThickness, bigonTurn, hx, hne]
  · simp only [h.collapsedThickness_eq hD hA hB, add_mul, Finset.sum_add_distrib,
      (D.isThinning_pieceThickness r).flow p, IsParallelBigon.sum_bigonTurn, zero_add]
    have key : ∀ j : Fin (D.bigonSize A), D.bigonTurnSign A j *
        ((if D.pieceHead (D.bigonPiece A B j) = p then (1 : ℤ) else 0) -
          if D.pieceTail (D.bigonPiece A B j) = p then 1 else 0) =
        (if D.bigonCycle A B (j + 1) = p then 1 else 0) -
          if D.bigonCycle A B j = p then 1 else 0 := fun j => by
      have e := h.ends j
      unfold bigonTurnSign
      split_ifs at e ⊢ <;> simp_all
    rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (D.bigonSize A)))
      fun j => if D.bigonCycle A B j = p then (1 : ℤ) else 0

/-- The thick edge between two thin sides leaves outwards, at its upper and at its lower end. -/
theorem turnsLeft_digon (D : DrawnDiagram) (c : Fin D.numCrossings) :
    TurnsLeft (D.node c 6 - D.node c 7) (D.node c 3 - D.node c 7) (D.node c 4 - D.node c 7) ∧
      TurnsLeft (D.node c 0 - D.node c 4) (D.node c 5 - D.node c 4) (D.node c 7 - D.node c 4) := by
  have hd : 0 < det2 (D.head (D.leftStrand c) - D.tail (D.leftStrand c))
      (D.head (D.rightStrand c) - D.tail (D.rightStrand c)) := by
    rcases D.strands c with ⟨h, hl, hr⟩ | ⟨h, hl, hr⟩ <;> rw [hl, hr]
    · exact h
    · have h' := (not_lt.1 h).lt_of_ne (D.crosses c).1
      simp only [det2] at h' ⊢
      linarith
  obtain ⟨-, X, hX, hX'⟩ := D.strands_cross c
  obtain ⟨a, p, ha, hp, hap, rfl⟩ := hX
  obtain ⟨a', q, ha', hq, haq, he⟩ := hX'
  obtain rfl : a = 1 - p := by linarith
  obtain rfl : a' = 1 - q := by linarith
  simp only [node, ladderNode]
  generalize D.tail (D.leftStrand c) = BL at hd he ⊢
  generalize D.head (D.leftStrand c) = TR at hd he ⊢
  generalize D.tail (D.rightStrand c) = BR at hd he ⊢
  generalize D.head (D.rightStrand c) = TL at hd he ⊢
  obtain ⟨u, rfl⟩ : ∃ u, TR = BL + u := ⟨TR - BL, by simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, TL = BR + v := ⟨TL - BR, by simp⟩
  obtain rfl : BR = BL + p • u - q • v := by
    linear_combination (norm := module) he
  simp only [add_sub_cancel_left] at hd
  have := mul_pos hp hd
  have := mul_pos hq hd
  have := mul_pos (show 0 < 1 - p by linarith) hd
  have := mul_pos (show 0 < 1 - q by linarith) hd
  refine ⟨Or.inr (Or.inr ⟨?_, ?_⟩), Or.inl ⟨?_, ?_⟩⟩ <;>
    simp [det2, halfway, ladderCentre] at * <;> ring_nf at * <;> linarith

open Classical in
/-- At a point of the cycle a further piece is a thick edge, which points outwards. -/
theorem IsParallelBigon.turnsLeft_of_piece (h : D.IsParallelBigon A B)
    (hD : ∀ e, D.colour e = 1) {r : D.State} (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (j : Fin (D.bigonSize A)) {x : D.Piece} (hx : D.pieceThickness r x ≠ 0) {q : ℝ × ℝ}
    (hq : D.pieceTail x = D.bigonCycle A B j ∧ D.pieceHead x = q ∨
      D.pieceTail x = q ∧ D.pieceHead x = D.bigonCycle A B j)
    (hn : q ≠ D.bigonCycle A B (j + 1)) (hp : q ≠ D.bigonCycle A B (j - 1)) :
    TurnsLeft (D.bigonCycle A B (j - 1) - D.bigonCycle A B j)
      (D.bigonCycle A B (j + 1) - D.bigonCycle A B j) (q - D.bigonCycle A B j) := by
  have e₀ := h.ends j
  have e₁ := h.ends (j - 1)
  rw [sub_add_cancel] at e₁
  have t₀ : D.pieceThickness r (D.bigonPiece A B j) ≠ 0 := by
    simp [h.thickness_bigonPiece hD hA hB j]
  have t₁ : D.pieceThickness r (D.bigonPiece A B (j - 1 : Fin _)) ≠ 0 := by
    simp [h.thickness_bigonPiece hD hA hB (j - 1)]
  set n := D.bigonCycle A B (j + 1) with hn'
  set m := D.bigonCycle A B (j - 1) with hm'
  -- the pieces at an inner point of a crossing
  have inner : ∀ c, (r c : ℕ) = 1 → ∀ k : Fin 8, 4 ≤ k → D.node c k = D.bigonCycle A B j →
      ∃ i, i ≠ 3 ∧ (ladderSource i = k ∧ q = D.node c (ladderTarget i) ∨
        ladderTarget i = k ∧ q = D.node c (ladderSource i)) := by
    intro c hc k hk hck
    rcases x with e | ⟨c', i⟩
    · rcases hq with ⟨h', -⟩ | ⟨-, h'⟩
      · exact absurd (hck.trans h'.symm) (D.inner_ne_end c hk e).1
      · exact absurd (hck.trans h'.symm) (D.inner_ne_end c hk e).2
    · obtain rfl : c' = c := by
        rcases hq with ⟨h', -⟩ | ⟨-, h'⟩ <;> exact (D.inner_inj hk (hck.trans h'.symm)).1.symm
      refine ⟨i, fun hi => hx ?_, ?_⟩
      · rw [hi, pieceThickness_crossing hD hc]
        rfl
      · rcases hq with ⟨h', h''⟩ | ⟨h'', h'⟩
        · exact .inl ⟨(D.inner_inj hk (hck.trans h'.symm)).2.symm, h''.symm⟩
        · exact .inr ⟨(D.inner_inj hk (hck.trans h'.symm)).2.symm, h''.symm⟩
  obtain ⟨j, hj⟩ := j
  set L := D.arcLength (A, false) with hL
  set L' := D.arcLength (A, true) with hL'
  have hsz : j < L + L' + 5 + 1 := hj
  have hvn : ∀ _ : j < L + L' + 5, n = D.bigonPoint A B (j + 1) := fun hlt => by
    rw [hn', bigonCycle, val_succ_bigon hlt]
  have hvm : 1 ≤ j → m = D.bigonPoint A B (j - 1) := fun hle => by
    rw [hm', bigonCycle, val_pred_bigon hle]
  have hB0 : D.node B 0 = D.arcPoint (A, false) L := h.tail_strand false
  have hB1 : D.node B 1 = D.arcPoint (A, true) L' := h.tail_strand true
  by_cases h0 : j = 0
  · subst h0
    have em : m = D.node A 6 := by
      rw [hm', bigonCycle, Fin.coe_sub_one,
        if_pos (show (⟨0, hj⟩ : Fin (D.bigonSize A)) = 0 from Fin.ext rfl)]
      simp [bigonPoint, ← hL, ← hL', show ¬L + L' + 5 ≤ L + 1 by omega,
        show ¬L + L' + 5 = L + 2 by omega, show ¬L + L' + 5 = L + 3 by omega]
    have en : n = D.node A 3 := by
      rw [hvn (by omega)]
      simp [bigonPoint, arcPoint]
      rfl
    have ej : D.bigonCycle A B ⟨0, hj⟩ = D.node A 7 := by simp [bigonCycle, bigonPoint]
    obtain ⟨i, hi, hiq⟩ := inner A hA 7 (by decide) ej.symm
    rw [em, en, ej]
    fin_cases i <;> simp [ladderSource, ladderTarget] at hiq hi <;> subst hiq
    · exact (D.turnsLeft_digon A).1
    · exact absurd em.symm hp
    · exact absurd en.symm hn
  by_cases h2 : j = L + 2
  · subst h2
    have em : m = D.node B 0 := by
      rw [hvm (by omega), hB0]
      simp [bigonPoint, ← hL]
    have en : n = D.node B 5 := by
      rw [hvn (by omega)]
      simp [bigonPoint, ← hL]
    have ej : D.bigonCycle A B ⟨L + 2, hj⟩ = D.node B 4 := by simp [bigonCycle, bigonPoint, ← hL]
    obtain ⟨i, hi, hiq⟩ := inner B hB 4 (by decide) ej.symm
    rw [em, en, ej]
    fin_cases i <;> simp [ladderSource, ladderTarget] at hiq hi <;> subst hiq
    · exact absurd em.symm hp
    · exact (D.turnsLeft_digon B).2
    · exact absurd en.symm hn
  by_cases h3 : j = L + 3
  · subst h3
    have em : m = D.node B 4 := by
      rw [hvm (by omega)]
      simp [bigonPoint, ← hL]
    have en : n = D.node B 1 := by
      rw [hvn (by omega), hB1]
      simp [bigonPoint, ← hL, ← hL']
    have ej : D.bigonCycle A B ⟨L + 3, hj⟩ = D.node B 5 := by simp [bigonCycle, bigonPoint, ← hL]
    obtain ⟨i, hi, hiq⟩ := inner B hB 5 (by decide) ej.symm
    fin_cases i <;> simp [ladderSource, ladderTarget] at hiq hi <;> subst hiq
    · exact absurd en.symm hn
    · exact absurd em.symm hp
  by_cases h6 : j = L + L' + 5
  · subst h6
    have em : m = D.node A 2 := by
      rw [hvm (by omega)]
      simp [bigonPoint, arcPoint, ← hL, ← hL', show ¬L + L' + 4 ≤ L + 1 by omega,
        show ¬L + L' + 4 = L + 2 by omega, show ¬L + L' + 4 = L + 3 by omega]
      rfl
    have en : n = D.node A 7 := by
      rw [hn', bigonCycle, Fin.val_add_one,
        if_pos (show (⟨L + L' + 5, hj⟩ : Fin (D.bigonSize A)) = Fin.last _ from Fin.ext rfl)]
      simp [bigonPoint]
    have ej : D.bigonCycle A B ⟨L + L' + 5, hj⟩ = D.node A 6 := by
      simp [bigonCycle, bigonPoint, ← hL, ← hL', show ¬L + L' + 5 ≤ L + 1 by omega,
        show ¬L + L' + 5 = L + 2 by omega, show ¬L + L' + 5 = L + 3 by omega]
    obtain ⟨i, hi, hiq⟩ := inner A hA 6 (by decide) ej.symm
    fin_cases i <;> simp [ladderSource, ladderTarget] at hiq hi <;> subst hiq
    · exact absurd en.symm hn
    · exact absurd em.symm hp
  -- a point of an arc
  obtain ⟨e, he⟩ : ∃ e, D.bigonCycle A B ⟨j, hj⟩ = D.head e := by
    simp only [bigonCycle, bigonPoint, ← hL, ← hL', if_neg h0, if_neg h2, if_neg h3]
    split_ifs <;> first
      | omega
      | exact ⟨_, rfl⟩
  exfalso
  have hpos : (⟨j, hj⟩ - 1 : Fin (D.bigonSize A)).val = j - 1 :=
    val_pred_bigon (show 1 ≤ j by omega)
  simp only [hpos] at e₁ t₁
  simp only at e₀
  by_cases hl : j ≤ L + 1
  · rw [if_pos (show j - 1 ≤ L + 1 by omega)] at e₁
    rw [if_pos hl] at e₀
    rcases hq with ⟨h', h''⟩ | ⟨h'', h'⟩
    · obtain rfl := D.eq_of_pieceTail_eq r hx t₀ (h'.trans he) (e₀.1.trans he)
      exact hn (h''.symm.trans e₀.2)
    · obtain rfl := D.eq_of_pieceHead_eq r hx t₁ (h'.trans he) (e₁.2.trans he)
      exact hp (h''.symm.trans e₁.1)
  · rw [if_neg hl] at e₀
    rw [if_neg (show ¬j - 1 ≤ L + 1 by omega)] at e₁
    rcases hq with ⟨h', h''⟩ | ⟨h'', h'⟩
    · obtain rfl := D.eq_of_pieceTail_eq r hx t₁ (h'.trans he) (e₁.1.trans he)
      exact hp (h''.symm.trans e₁.2)
    · obtain rfl := D.eq_of_pieceHead_eq r hx t₀ (h'.trans he) (e₀.2.trans he)
      exact hn (h''.symm.trans e₀.1)

open Classical in
/-- **The step round the bigon.**  The resolution with both thick webs and the web in which the
bigon has collapsed differ by a unit of flow round the cycle, which bounds on its right. -/
theorem IsParallelBigon.isCycleStep (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    {r : D.State} (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) :
    IsCycleStep (D.resolution r) (D.pieceWeb (h.isThinning_collapsed hD hA hB)) 1
      (D.bigonCycle A B) false := by
  set hT := h.isThinning_collapsed hD hA hB
  have piece : ∀ u : Fin (D.resolution r).numEdges ⊕ Fin (D.pieceWeb hT).numEdges, ∃ x,
      D.pieceThickness r x ≠ 0 ∧ unionTail (D.resolution r) (D.pieceWeb hT) u = D.pieceTail x ∧
        unionHead (D.resolution r) (D.pieceWeb hT) u = D.pieceHead x := by
    rintro (i | i)
    · exact ⟨_, D.pieceThickness_pieceAt r i, rfl, rfl⟩
    · exact ⟨_, mt (hT.vanish _) (thickness_supportAt i), rfl, rfl⟩
  refine ⟨Nat.one_pos, by simp only [bigonSize]; omega, (bigonCycle_injective A B), fun p q => ?_,
    fun u v => ?_, fun j q hn hp hjoin => ?_, fun p => ?_⟩
  · rw [← D.pieceWeb_pieceThickness r, netFlow_pieceWeb, netFlow_pieceWeb, Nat.cast_one, one_mul]
    simp only [h.collapsedThickness_eq hD hA hB, add_mul, Finset.sum_add_distrib,
      IsParallelBigon.sum_bigonTurn, add_right_inj]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := h.ends j
    unfold bigonTurnSign
    by_cases hl : j.val ≤ D.arcLength (A, false) + 1
    · rw [if_pos hl] at e ⊢
      rw [e.1, e.2, one_mul]
    · rw [if_neg hl] at e ⊢
      rw [e.1, e.2, neg_one_mul, neg_sub]
      congr 1 <;> simp only [and_comm]
  · obtain ⟨x, hx, hxt, hxh⟩ := piece u
    obtain ⟨y, hy, hyt, hyh⟩ := piece v
    rw [hxt, hxh, hyt, hyh]
    by_cases hxy : x = y
    · exact .inl (by rw [hxy])
    · exact .inr (D.piece_meet r hxy hx hy)
  · simp only [Bool.false_eq_true, if_false]
    obtain ⟨u, hu⟩ : ∃ u : Fin (D.resolution r).numEdges ⊕ Fin (D.pieceWeb hT).numEdges,
        unionTail (D.resolution r) (D.pieceWeb hT) u = D.bigonCycle A B j ∧
            unionHead (D.resolution r) (D.pieceWeb hT) u = q ∨
          unionTail (D.resolution r) (D.pieceWeb hT) u = q ∧
            unionHead (D.resolution r) (D.pieceWeb hT) u = D.bigonCycle A B j := by
      have key : ∀ Δ : PlaneWeb, Δ.Joins (D.bigonCycle A B j) q → ∃ e,
          Δ.tail e = D.bigonCycle A B j ∧ Δ.head e = q ∨
            Δ.tail e = q ∧ Δ.head e = D.bigonCycle A B j := by
        rintro Δ ⟨⟨e, he⟩, rfl⟩
        refine ⟨e, ?_⟩
        unfold PlaneWeb.farEnd
        split_ifs with ht
        · exact .inl ⟨ht, rfl⟩
        · exact .inr ⟨rfl, he.resolve_left ht⟩
      rcases hjoin with hj | hj
      · obtain ⟨e, he⟩ := key _ hj
        exact ⟨.inl e, he⟩
      · obtain ⟨e, he⟩ := key _ hj
        exact ⟨.inr e, he⟩
    obtain ⟨x, hx, hxt, hxh⟩ := piece u
    rw [hxt, hxh] at hu
    exact h.turnsLeft_of_piece hD hA hB j hx hu hn hp
  · exact D.ncard_union_pieceWeb_le (D.isThinning_pieceThickness r) hT p

end DrawnDiagram

end GlFoam
