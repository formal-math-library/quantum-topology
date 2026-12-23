/-
The steps round a parallel bigon as relations of colourings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.PiecePaths

/-!
# Steps round a parallel bigon

Let both crossings of the bigon have their thick webs.  A step that smooths one of them relates
the colourings that agree outside and go straight on at it, and down the cycle and back every two
colourings that agree outside are related, by one path.  So the composites that come back to a
smoothed crossing relate only equal colourings.

* `GlFoam.DrawnDiagram.IsParallelBigon.change_iff_straight`: the step at a crossing.
* `GlFoam.DrawnDiagram.IsParallelBigon.change_iff_collapse`: the step round the cycle.
* `GlFoam.DrawnDiagram.IsParallelBigon.eq_of_smooth`: a smoothed crossing knows its colouring from
  outside.
-/

namespace GlFoam

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {A B c : Fin D.numCrossings} {r r' : D.State}
  {κ κ' : D.Piece → Finset (Fin N)}

/-- The pieces on the right of a collapsed bigon are absent. -/
theorem IsParallelBigon.collapsedThickness_right (h : D.IsParallelBigon A B)
    (hD : ∀ e, D.colour e = 1) (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) :
    D.collapsedThickness A B r (.inr (A, 6)) = 0 := by
  have hlt : D.arcLength (A, false) + D.arcLength (A, true) + 4 < D.bigonSize A := by
    simp only [bigonSize]; omega
  have hj : D.bigonPiece A B (D.arcLength (A, false) + D.arcLength (A, true) + 4) =
      .inr (A, 6) := by
    simp only [bigonPiece]
    repeat rw [if_neg (by omega)]
    simp
  have e := h.collapsedThickness_eq hD hA hB (r := r) (D.bigonPiece A B (Fin.mk _ hlt).val)
  rw [h.bigonTurn_bigonPiece ⟨_, hlt⟩, bigonTurnSign, h.thickness_bigonPiece hD hA hB,
    if_neg (by simp only; omega)] at e
  simp only [hj] at e
  omega

/-- A state in which one crossing of the bigon is smoothed knows its colourings from outside. -/
theorem IsParallelBigon.eq_of_smooth (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) (hcc : c = A ∨ c = B)
    (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = 0)
    (hκ : D.IsPieceColouring (D.pieceThickness r') κ)
    (hκ' : D.IsPieceColouring (D.pieceThickness r') κ')
    (he : Set.EqOn κ κ' (D.bigonLocal A B)ᶜ) : κ = κ' := by
  refine h.eq_of_eqOn hD (D.isThinning_pieceThickness r') (fun d hd => ?_) hκ hκ'
    (fun x hx => he hx) ?_
  · by_cases hdc : d = c
    · subst hdc
      exact .inr (by simp [pieceThickness_smooth hD hc])
    · have : (r' d : ℕ) = 1 := by
        rw [hne d hdc]
        rcases hd with rfl | rfl <;> assumption
      exact .inl (by simp [pieceThickness_crossing hD this])
  · obtain ⟨-, a1, b6, -⟩ := h.not_mem_local
    rcases hcc with rfl | rfl
    · rw [(h.right_of_smooth hD hκ).1 hc, (h.right_of_smooth hD hκ').1 hc, he a1]
    · rw [(h.right_of_smooth hD hκ).2 hc, (h.right_of_smooth hD hκ').2 hc, he b6]

/-- A collapsed bigon knows its colourings from outside. -/
theorem IsParallelBigon.eq_of_collapsed (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (hκ : D.IsPieceColouring (D.collapsedThickness A B r) κ)
    (hκ' : D.IsPieceColouring (D.collapsedThickness A B r) κ')
    (he : Set.EqOn κ κ' (D.bigonLocal A B)ᶜ) : κ = κ' := by
  have hT := h.isThinning_collapsed hD hA hB
  refine h.eq_of_eqOn hD hT (fun d hd => .inl (hT.vanish _ ?_)) hκ hκ' (fun x hx => he hx) ?_
  · rcases hd with rfl | rfl <;> simp [pieceThickness_crossing hD, hA, hB]
  · rw [hκ.eq_empty (h.collapsedThickness_right hD hA hB),
      hκ'.eq_empty (h.collapsedThickness_right hD hA hB)]

/-- **The step at a crossing** relates the colourings that agree outside and go straight on. -/
theorem IsParallelBigon.change_iff_straight (h : D.IsParallelBigon A B)
    (hD : ∀ e, D.colour e = 1) (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) (hcc : c = A ∨ c = B)
    (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = 0)
    (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hκ' : D.IsPieceColouring (D.pieceThickness r') κ') :
    (∃ a, D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ κ') ↔
      Set.EqOn κ κ' (D.bigonLocal A B)ᶜ ∧ D.IsStraightAt c κ := by
  have hc1 : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
  constructor
  · rintro ⟨a, hs⟩
    refine ⟨fun x hx => (eqOn_of_step hcc hne hD hs hx).symm, ?_⟩
    have e1 := hs.eq_of_eq (x := .inr (c, 1))
      (by simp [pieceThickness_crossing hD hc1, pieceThickness_smooth hD hc])
    have e6 := hs.eq_of_eq (x := .inr (c, 6))
      (by simp [pieceThickness_crossing hD hc1, pieceThickness_smooth hD hc])
    show κ _ = κ _
    rw [← e1, ← e6]
    exact (hκ'.straight (by simp [pieceThickness_smooth hD hc])
      (by simp [pieceThickness_smooth hD hc])).1
  · rintro ⟨he, hs⟩
    obtain ⟨a, κ'', hκ'', hch⟩ := exists_smoothen hD hne hc1 hc hκ hs
    refine ⟨a, ?_⟩
    rwa [h.eq_of_smooth hD hA hB hcc hne hc hκ' hκ''
      fun x hx => (he hx).symm.trans (eqOn_of_step hcc hne hD hch hx).symm]

/-- Over every colouring of a smoothed crossing one goes straight on there. -/
theorem IsParallelBigon.exists_above (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) (hcc : c = A ∨ c = B)
    (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = 0)
    (hκ : D.IsPieceColouring (D.pieceThickness r') κ) :
    ∃ κ', D.IsPieceColouring (D.pieceThickness r) κ' ∧ Set.EqOn κ' κ (D.bigonLocal A B)ᶜ ∧
      D.IsStraightAt c κ' := by
  have hg := D.isThinning_pieceThickness r'
  have hc1 : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
  have thick : ∀ d, d ≠ c → (r d : ℕ) = 1 → D.pieceThickness r' (.inr (d, 3)) = 0 := fun d hd h1 => by
    simp [pieceThickness_crossing hD (hne d hd ▸ h1)]
  obtain ⟨s1, s7, -, -⟩ := hκ.straight (c := c) (by simp [pieceThickness_smooth hD hc])
    (by simp [pieceThickness_smooth hD hc])
  obtain ⟨e0, e1⟩ := h.side_ends hD hg hκ
  have hd : Disjoint (κ (.inr (c, 0))) (κ (.inr (c, 1))) := by
    rcases hcc with rfl | rfl
    · rw [s7, s1, ← e0, ← e1]
      exact (hκ.disjoint (thick B h.ne.symm hB)).1
    · rw [e0, e1]
      exact (hκ.disjoint (thick A h.ne hA)).2.1.symm
  obtain ⟨a, κ', hκ', hs⟩ := exists_thicken hD (fun d hd => (hne d hd).symm) hc hc1 hκ hd
  exact ⟨κ', hκ', (h.change_iff_straight hD hA hB hcc hne hc hκ' hκ).1 ⟨a, hs.symm⟩⟩

/-- Under every colouring of the two thick crossings one has either of them smoothed. -/
theorem IsParallelBigon.exists_below (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) (hcc : c = A ∨ c = B)
    (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = 0)
    (hκ : D.IsPieceColouring (D.pieceThickness r) κ) :
    ∃ κ', D.IsPieceColouring (D.pieceThickness r') κ' ∧ Set.EqOn κ κ' (D.bigonLocal A B)ᶜ := by
  have hc1 : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
  obtain ⟨κ₁, hκ₁, he, hs⟩ := h.exists_straight hD hA hB hcc hκ
  obtain ⟨a, κ', hκ', hch⟩ := exists_smoothen hD hne hc1 hc hκ₁ hs
  exact ⟨κ', hκ', fun x hx => (he x hx).trans (eqOn_of_step hcc hne hD hch hx).symm⟩

/-- **The step round the cycle** relates the colourings that agree outside. -/
theorem IsParallelBigon.change_iff_collapse (h : D.IsParallelBigon A B)
    (hD : ∀ e, D.colour e = 1) (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hκ' : D.IsPieceColouring (D.collapsedThickness A B r) κ') :
    (∃ a, D.IsPigmentChange a (D.pieceThickness r) (D.collapsedThickness A B r) κ κ') ↔
      Set.EqOn κ κ' (D.bigonLocal A B)ᶜ := by
  refine ⟨fun ⟨a, hs⟩ x hx => (h.eqOn_of_collapse hD hA hB hs hx).symm, fun he => ?_⟩
  obtain ⟨a, κ'', -, hκ'', hs⟩ := h.exists_collapse hD hA hB hκ
  refine ⟨a, ?_⟩
  rwa [h.eq_of_collapsed hD hA hB hκ' hκ''
    fun x hx => (he hx).symm.trans (h.eqOn_of_collapse hD hA hB hs hx).symm]

end DrawnDiagram

end GlFoam
