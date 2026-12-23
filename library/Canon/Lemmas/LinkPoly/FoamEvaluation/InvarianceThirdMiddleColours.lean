/-
Colourings round the digon of a middle corner.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CrossingRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdDigon

/-!
# Colourings round the digon

In a middle corner each side of the digon carries the pigments with which it leaves the first
crossing, and the last crossing can be smoothed exactly when these are those with which it is left.
A colouring of the middle corner collapses, and the collapsed digon opens at either of its two
pigments, so it opens once to a colouring that can be smoothed and once to one that cannot.

* `GlFoam.DrawnDiagram.IsBraidTriangle.entries_last`: what comes into the last crossing.
* `GlFoam.DrawnDiagram.IsBraidTriangle.straight_of_step`: colourings over the corner below.
* `GlFoam.DrawnDiagram.IsBraidTriangle.exists_collapse`: the collapse.
* `GlFoam.DrawnDiagram.IsBraidTriangle.exists_open`: the openings, known from their pigments by
  `GlFoam.DrawnDiagram.IsBraidTriangle.open_pigment`.
-/

namespace GlFoam

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {l : Bool} {c : Fin 3 → Fin D.numCrossings} {r rA s : D.State}
  {g : D.Piece → ℕ} {a : Fin N} {κ κ' : D.Piece → Finset (Fin N)}

/-- The thicknesses at the crossings after the collapse. -/
theorem IsBraidTriangle.digonThickness_eq (h : D.IsBraidTriangle l c) (hr : IsMiddleCorner c r)
    (hD : D.IsUncoloured) (i : Fin 3) (k : Fin 8) :
    D.digonThickness l c r (.inr (c i, k)) =
      ((middleLabel i k : ℤ) + 1 * LocalStep.flow (digonWalk l) i k).toNat := by
  rw [digonThickness, shiftThickness_local h.injective (isLocalWalk_digon l)
    (hr.pieceThickness_eq hD)]
  rfl

/-- Of the two sides that leave the first crossing one is doubled and the other vanishes. -/
theorem IsBraidTriangle.digonThickness_exit (h : D.IsBraidTriangle l c) (hr : IsMiddleCorner c r)
    (hD : D.IsUncoloured) :
    D.digonThickness l c r (D.exitPiece (c 0, l)) = 0 ∧
      D.digonThickness l c r (D.exitPiece (c 0, !l)) = 2 ∧
      ∀ b, D.digonThickness l c r (D.exitPiece (c 2, b)) = 1 := by
  refine ⟨?_, ?_, fun b => ?_⟩
  · rw [exitPiece, h.digonThickness_eq hr hD]
    cases l <;> rfl
  · rw [exitPiece, h.digonThickness_eq hr hD]
    cases l <;> rfl
  · rw [exitPiece, h.digonThickness_eq hr hD]
    cases l <;> cases b <;> rfl

/-- What leaves a crossing has thickness one. -/
theorem IsUncoloured.pieceThickness_exitPiece (hD : D.IsUncoloured) (s : D.State)
    (x : Fin D.numCrossings × Bool) :
    D.pieceThickness s (D.exitPiece x) = 1 ∧ D.pieceThickness s (D.entryPiece x) = 1 := by
  obtain ⟨d, b⟩ := x
  cases b <;> simp [exitPiece, entryPiece, hD.pieceThickness_inr]

/-- At a smoothed crossing what comes in on one side leaves on the other. -/
theorem IsPieceColouring.entry_eq_exit (hκ : D.IsPieceColouring g κ) {d : Fin D.numCrossings}
    (h4 : g (.inr (d, 4)) = 0) (h5 : g (.inr (d, 5)) = 0) (b : Bool) :
    κ (D.entryPiece (d, b)) = κ (D.exitPiece (d, !b)) := by
  obtain ⟨e16, e07, -, -⟩ := hκ.straight h4 h5
  cases b
  · exact e16
  · exact e07

/-- A change of thicknesses round the digon is one on its sides. -/
theorem digonThickness_cases (x : D.Piece) :
    D.digonThickness l c r x = D.pieceThickness r x ∨
      ∃ j, ((D.localWalk c (digonWalk l)).get j).1 = x := by
  by_cases hx : ∃ j, ((D.localWalk c (digonWalk l)).get j).1 = x
  · exact .inr hx
  · refine .inl ?_
    rw [digonThickness, shiftThickness, D.walkFlow_of_notMem fun j e => hx ⟨j, e⟩]
    simp

namespace IsBraidTriangle

variable (h : D.IsBraidTriangle l c)

include h in
/-- With the middle crossing smoothed, what leaves the first crossing comes into the last one. -/
theorem entries_last (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning s g)
    (hs : (s (c 1) : ℕ) = 0) (hD : D.IsUncoloured) :
    κ (D.entryPiece (c 2, !l)) = κ (D.exitPiece (c 0, l)) ∧
      κ (D.entryPiece (c 2, l)) = κ (D.exitPiece (c 0, !l)) := by
  have z : ∀ k : Fin 8, k = 4 ∨ k = 5 → g (.inr (c 1, k)) = 0 := fun k hk =>
    hg.vanish _ (by rcases hk with rfl | rfl <;> simp [pieceThickness_smooth hD hs])
  constructor
  · rw [← h.arc₁₂, hκ.entryPiece_arcEnd hg, ← hκ.entry_eq_exit (z 4 (.inl rfl)) (z 5 (.inr rfl)),
      ← h.arc₀₁, hκ.entryPiece_arcEnd hg]
  · rw [← h.arc₀₂, hκ.entryPiece_arcEnd hg]

variable (hr : IsMiddleCorner c r) (hD : D.IsUncoloured)

include h hr hD

/-- The sides of the digon carry what leaves the first crossing. -/
theorem side_colour (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning r g)
    (j : Fin (D.localWalk c (digonWalk l)).length) :
    κ ((D.localWalk c (digonWalk l)).get j).1 = κ (D.exitPiece
      (c 0, if ((D.localWalk c (digonWalk l)).get j).2 then !l else l)) := by
  obtain ⟨-, -, -, d5, -, -⟩ := hκ.disjoint (c := c 0)
    (hg.vanish _ (by simp [pieceThickness_crossing hD hr.first]))
  obtain ⟨-, -, e4, -, -, -⟩ := hκ.disjoint (c := c 2)
    (hg.vanish _ (by simp [pieceThickness_crossing hD hr.third]))
  obtain ⟨b16, b07, b20, b31⟩ := hκ.straight (c := c 1)
    (hg.vanish _ (by simp [pieceThickness_smooth hD hr.second]))
    (hg.vanish _ (by simp [pieceThickness_smooth hD hr.second]))
  obtain ⟨k₁, k₂⟩ := h.entries_last hκ hg hr.second hD
  have k₀ := hκ.entryPiece_arcEnd hg (c 0, l)
  rw [h.arc₀₁] at k₀
  have hstep : ∀ t ∈ digonWalk l,
      κ (.inr (c t.crossing, t.piece)) = κ (D.exitPiece (c 0, if t.up then !l else l)) := by
    simp only [IsStraightAt] at b16
    cases l <;>
      simp [digonWalk, digonHead, digonUp, digonDown, exitPiece, entryPiece] at k₀ k₁ k₂ ⊢ <;>
      simp_all
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 (List.get_mem (D.localWalk c (digonWalk l)) j)
  obtain ⟨hb, hu | hu⟩ := mem_localBlock.1 hu <;> rw [hb]
  · rw [hu]
    exact hstep t ht
  · obtain ⟨b, he, hz⟩ := of_mem_localRun hu
    rw [hκ.eq_of_mem_plainRun hg hz, exitPiece_of_exitSide he]
    exact hstep t ht

/-- **The digon collapses** at the pigment of the side through the middle crossing. -/
theorem exists_collapse (hκ : D.IsPieceColouring (D.pieceThickness r) κ) :
    ∃ a κ', κ (D.exitPiece (c 0, l)) = {a} ∧ D.IsPieceColouring (D.digonThickness l c r) κ' ∧
      D.IsPigmentChange a (D.pieceThickness r) (D.digonThickness l c r) κ κ' := by
  have hg := D.isThinning_pieceThickness r
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1
    ((hκ.card _).trans (hD.pieceThickness_exitPiece r (c 0, l)).1)
  obtain ⟨-, hd, -⟩ := hκ.disjoint (c := c 0) (by simp [pieceThickness_crossing hD hr.first])
  obtain ⟨κ', h', hs⟩ := exists_pigmentChange hg (h.isThinning_digon hr hD) hκ a fun x => by
    rcases digonThickness_cases (l := l) (c := c) (r := r) x with e | ⟨j, rfl⟩
    · exact .inl e
    · obtain ⟨-, e₁, e₂, -⟩ := h.digon_side hr hD j
      have hcol := h.side_colour hr hD hκ hg j
      by_cases hb : ((D.localWalk c (digonWalk l)).get j).2 = true
      · rw [if_pos hb] at e₂ hcol
        refine .inr (.inl ⟨by omega, ?_⟩)
        rw [hcol]
        have hmem : a ∈ κ (D.exitPiece (c 0, l)) := by simp [ha]
        cases l
        · exact Finset.disjoint_right.1 hd hmem
        · exact Finset.disjoint_left.1 hd hmem
      · rw [if_neg hb] at e₂ hcol
        exact .inr (.inr ⟨by omega, by rw [hcol, ha]; exact Finset.mem_singleton_self a⟩)
  exact ⟨a, κ', ha, h', hs⟩

/-- **The collapsed digon opens** at either of its pigments. -/
theorem exists_open (hκ : D.IsPieceColouring (D.digonThickness l c r) κ)
    (ha : a ∈ κ (D.exitPiece (c 0, !l))) :
    ∃ κ', D.IsPieceColouring (D.pieceThickness r) κ' ∧
      D.IsPigmentChange a (D.digonThickness l c r) (D.pieceThickness r) κ κ' := by
  have hW := h.isThinning_digon hr hD
  obtain ⟨κ', h', hs⟩ :=
    exists_pigmentChange hW (D.isThinning_pieceThickness r) hκ a fun x => by
      rcases digonThickness_cases (l := l) (c := c) (r := r) x with e | ⟨j, rfl⟩
      · exact .inl e.symm
      · obtain ⟨-, e₁, e₂, -⟩ := h.digon_side hr hD j
        have hcol := h.side_colour hr hD hκ hW j
        by_cases hb : ((D.localWalk c (digonWalk l)).get j).2 = true
        · rw [if_pos hb] at e₂ hcol
          exact .inr (.inr ⟨by omega, hcol ▸ ha⟩)
        · rw [if_neg hb] at e₂
          exact .inr (.inl ⟨by omega, by rw [hκ.eq_empty e₂]; exact Finset.notMem_empty a⟩)
  exact ⟨κ', h', hs⟩

/-- An opening is at the pigment of its side through the middle crossing. -/
theorem open_pigment (hκ : D.IsPieceColouring (D.digonThickness l c r) κ)
    (hs : D.IsPigmentChange a (D.digonThickness l c r) (D.pieceThickness r) κ κ') :
    κ' (D.exitPiece (c 0, l)) = {a} ∧ a ∈ κ (D.exitPiece (c 0, !l)) := by
  obtain ⟨e₁, e₂, -⟩ := h.digonThickness_exit hr hD
  refine ⟨?_, hs.mem_of_pred (by rw [e₂, (hD.pieceThickness_exitPiece _ _).1])⟩
  rw [(hs.of_succ (by rw [e₁, (hD.pieceThickness_exitPiece _ _).1])).2, hκ.eq_empty e₁,
    insert_empty_eq]

/-- The pigments of the collapsed digon are those that leave the last crossing. -/
theorem digon_pigments (hκ : D.IsPieceColouring (D.digonThickness l c r) κ) :
    κ (D.exitPiece (c 0, !l)) =
      κ (D.exitPiece (c 2, l)) ∪ κ (D.exitPiece (c 2, !l)) := by
  have hW := h.isThinning_digon hr hD
  obtain ⟨-, -, -, -, e2, e2'⟩ := hκ.disjoint (c := c 2)
    (hW.vanish _ (by simp [pieceThickness_crossing hD hr.third]))
  obtain ⟨k₁, k₂⟩ := h.entries_last hκ hW hr.second hD
  rw [hκ.eq_empty (h.digonThickness_exit hr hD).1] at k₁
  cases l <;> simp [exitPiece, entryPiece] at k₁ k₂ ⊢ <;> simp_all [Finset.union_comm]

variable (hne : ∀ d, d ≠ c 2 → rA d = r d) (hA : (rA (c 2) : ℕ) = 0)

include hne hA

/-- Above every colouring of the corner below there is one of the middle corner. -/
theorem exists_middle (hκ : D.IsPieceColouring (D.pieceThickness rA) κ) :
    ∃ a κ', D.IsPieceColouring (D.pieceThickness r) κ' ∧
      D.IsPigmentChange a (D.pieceThickness rA) (D.pieceThickness r) κ κ' := by
  obtain ⟨h01, h02, h12⟩ := h.ne
  refine exists_thicken hD (fun d hd => (hne d hd).symm) hA hr.third hκ ?_
  obtain ⟨k₁, k₂⟩ := h.entries_last hκ (D.isThinning_pieceThickness rA)
    (by rw [hne _ h12]; exact hr.second) hD
  obtain ⟨-, hd, -⟩ := hκ.disjoint (c := c 0)
    (by simp [pieceThickness_crossing hD ((congrArg Fin.val (hne _ h02)).trans hr.first)])
  cases l <;> simp [exitPiece, entryPiece] at k₁ k₂ <;> rw [k₁, k₂]
  all_goals first | exact hd | exact hd.symm

omit hne in
/-- **A colouring over the corner below is straight at the last crossing**: the sides of the digon
leave it as they came. -/
theorem straight_of_step (hκA : D.IsPieceColouring (D.pieceThickness rA) κ)
    (hκ' : D.IsPieceColouring (D.pieceThickness r) κ')
    (hs : D.IsPigmentChange a (D.pieceThickness rA) (D.pieceThickness r) κ κ') :
    κ' (D.exitPiece (c 0, l)) = κ' (D.exitPiece (c 2, l)) ∧
      κ' (D.exitPiece (c 0, !l)) = κ' (D.exitPiece (c 2, !l)) := by
  obtain ⟨k₁, k₂⟩ := h.entries_last hκ' (D.isThinning_pieceThickness r) hr.second hD
  have z : ∀ k : Fin 8, k = 4 ∨ k = 5 → D.pieceThickness rA (.inr (c 2, k)) = 0 := fun k hk => by
    rcases hk with rfl | rfl <;> simp [pieceThickness_smooth hD hA]
  have keep : ∀ x, κ' (D.exitPiece x) = κ (D.exitPiece x) ∧
      κ' (D.entryPiece x) = κ (D.entryPiece x) := fun x =>
    ⟨hs.eq_of_eq (by simp [(hD.pieceThickness_exitPiece _ x).1]),
      hs.eq_of_eq (by simp [(hD.pieceThickness_exitPiece _ x).2])⟩
  constructor
  · rw [← k₁, (keep _).2, hκA.entry_eq_exit (z 4 (.inl rfl)) (z 5 (.inr rfl)), Bool.not_not,
      ← (keep _).1]
  · rw [← k₂, (keep _).2, hκA.entry_eq_exit (z 4 (.inl rfl)) (z 5 (.inr rfl)), ← (keep _).1]

omit hA in
/-- A straight colouring of the middle corner lies over one of the corner below. -/
theorem exists_below (hA : (rA (c 2) : ℕ) = 0) (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hl : κ (D.exitPiece (c 0, l)) = κ (D.exitPiece (c 2, l))) :
    ∃ a κ', D.IsPieceColouring (D.pieceThickness rA) κ' ∧
      D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness rA) κ κ' := by
  refine exists_smoothen hD hne hr.third hA hκ ?_
  obtain ⟨k₁, -⟩ := h.entries_last hκ (D.isThinning_pieceThickness r) hr.second hD
  rw [hl] at k₁
  obtain ⟨d01, d67, -, -, e2, e2'⟩ := hκ.disjoint (c := c 2)
    (by simp [pieceThickness_crossing hD hr.third])
  show κ _ = κ _
  cases l <;> simp [exitPiece, entryPiece] at k₁
  · rw [← Finset.union_sdiff_cancel_left d01, ← e2, e2', k₁,
      Finset.union_sdiff_cancel_right d67]
  · exact k₁

end IsBraidTriangle

end DrawnDiagram

end GlFoam
