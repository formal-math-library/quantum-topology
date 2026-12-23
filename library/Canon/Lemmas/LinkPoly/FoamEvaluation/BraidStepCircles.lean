/-
The circles of a coloured step of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidColouringWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepPaths

/-!
# Circles of the unit and the counit

In the membrane between two coloured resolutions that differ at a straight letter two pigments
part along the side of the square at the thick edge alone, and only if they are the colours there.
The events that both resolutions have are joined by verticals and the pair of the thick edge by
this side.  So the circles with references and the change of the gauge see only the pair: one is
born in the unit, one dies in the counit.

* `GlFoam.BraidDrawing.parted_piecesAt_eventPoint`: parting at the ends of a thick edge.
* `GlFoam.BraidDrawing.hasArcs_step`: the arcs of a coloured step.
* `GlFoam.BraidDrawing.even_circles_membrane_unit`,
  `GlFoam.BraidDrawing.even_circles_membrane_counit`.
-/

namespace GlFoam

open Triangulation

set_option maxSynthPendingDepth 3

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ}

/-- Two pigments part at the ends of a thick edge that has both. -/
theorem parted_piecesAt_eventPoint {r : (diagram w).State} (a : LevelColouring w N r)
    {c : Fin w.length} (hc : wide w r c = true) (e : Bool) {i j : Fin N} (hij : i ≠ j)
    (h : let z := a.1 (if e then c.succ else c.castSucc)
      z (lo w c) = j ∧ z (hi w c) = i ∨ z (lo w c) = i ∧ z (hi w c) = j) :
    Parted ((diagram w).piecesAt (pieceColour w N r a.1) (eventPoint w (c, e))) i j := by
  have col : ∀ k : Fin 8, pieceColour w N r a.1 (.inr (c, k)) = ladderColour w N r a.1 c k :=
    fun _ => rfl
  cases e
  · have hp : eventPoint w (c, false) = (diagram w).node c 4 := (ptPos_ladderPt w c 4)
    have h₀ : pieceColour w N r a.1 (.inr (c, 0)) ∈
        (diagram w).piecesAt (pieceColour w N r a.1) (eventPoint w (c, false)) :=
      ⟨_, Or.inr (hp ▸ rfl), rfl⟩
    have h₄ : pieceColour w N r a.1 (.inr (c, 4)) ∈
        (diagram w).piecesAt (pieceColour w N r a.1) (eventPoint w (c, false)) :=
      ⟨_, Or.inr (hp ▸ rfl), rfl⟩
    simp only [Bool.false_eq_true, if_false] at h
    simp only [col, ladderColour, hc, if_true] at h₀ h₄
    rcases h with ⟨hl, hh⟩ | ⟨hl, hh⟩
    · exact ⟨⟨_, h₀, by simp [hh, hij.symm]⟩, ⟨_, h₄, by simp [hl, hij]⟩⟩
    · exact ⟨⟨_, h₄, by simp [hl, hij.symm]⟩, ⟨_, h₀, by simp [hh, hij]⟩⟩
  · have hp : eventPoint w (c, true) = (diagram w).node c 7 := (ptPos_ladderPt w c 7)
    have h₅ : pieceColour w N r a.1 (.inr (c, 5)) ∈
        (diagram w).piecesAt (pieceColour w N r a.1) (eventPoint w (c, true)) :=
      ⟨_, Or.inl (hp ▸ rfl), rfl⟩
    have h₇ : pieceColour w N r a.1 (.inr (c, 7)) ∈
        (diagram w).piecesAt (pieceColour w N r a.1) (eventPoint w (c, true)) :=
      ⟨_, Or.inl (hp ▸ rfl), rfl⟩
    simp only [if_true] at h
    simp only [col, ladderColour, hc, if_true] at h₅ h₇
    rcases h with ⟨hl, hh⟩ | ⟨hl, hh⟩
    · exact ⟨⟨_, h₇, by simp [hh, hij.symm]⟩, ⟨_, h₅, by simp [hl, hij]⟩⟩
    · exact ⟨⟨_, h₅, by simp [hl, hij.symm]⟩, ⟨_, h₇, by simp [hh, hij]⟩⟩

variable (w N)

/-- The arcs of a coloured step between two resolutions with the same colours at the levels. -/
abbrev stepArcs (c : Fin w.length) (r r' : (diagram w).State)
    (a : Fin (w.length + 1) → Fin m → Fin N) (i j : Fin N) :
    (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop :=
  SlabFoam.StepArc (fun p => Parted ((diagram w).piecesAt (pieceColour w N r a) p) i j)
    (fun p => Parted ((diagram w).piecesAt (pieceColour w N r' a) p) i j)
    fun p q => ∃ x, (diagram w).IsSquarePiece c x ∧
      s((diagram w).pieceTail x, (diagram w).pieceHead x) = s(p, q) ∧
      Parted ((diagram w).piecesOn (pieceColour w N r a) (pieceColour w N r' a)
        (a c.castSucc (lo w c)) x) i j

variable {w N} {s t : (diagram w).State} {c : Fin w.length}
  {a : LevelColouring w N s} {b : LevelColouring w N t}

/-- Along the square two pigments part only on the side of the thick edge. -/
theorem parted_piecesOn_iff (hab : b.1 = a.1) (hne : wide w t c ≠ wide w s c) {i j : Fin N}
    {x : (diagram w).Piece} (hx : (diagram w).IsSquarePiece c x) :
    Parted ((diagram w).piecesOn (pieceColour w N s a.1) (pieceColour w N t a.1)
        (a.1 c.castSucc (lo w c)) x) i j ↔
      x = .inr (c, 2) ∧
        (IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) ∨
          IsPositiveAt j i (w.get c).1.1 (a.1 c.castSucc)) := by
  obtain ⟨hkeep, hd⟩ := straight_of_levels_eq hne hab
  obtain ⟨k, hk, rfl⟩ := hx
  have hs : pieceColour w N s a.1 (.inr (c, k)) = ladderColour w N s a.1 c k := rfl
  have ht : pieceColour w N t a.1 (.inr (c, k)) = ladderColour w N t a.1 c k := rfl
  simp only [DrawnDiagram.piecesOn, hs, ht, ladderColour, isPositiveAt_iff, hkeep]
  cases hws : wide w s c <;> cases hwt : wide w t c <;> simp_all only [ne_eq, not_true_eq_false]
  all_goals
    rcases hk with rfl | rfl | rfl | rfl <;> simp [Parted] <;> grind

variable {P : Fin 4 → ℝ × ℝ}
  {hs : IsSquareStep ((diagram w).resolution s) ((diagram w).resolution t) P}
  {y : Colouring N (FoamBetween.membrane hs).toSlab.toFoam}
  (hP : (diagram w).IsSquareOf c P) (hoff : ∀ d, d ≠ c → wide w t d = wide w s d)
  (hne : wide w t c ≠ wide w s c)
  (hb : (FoamBetween.membrane hs).bottomPigments y = (levelColouringEquiv w N s a).1)
  (ht : (FoamBetween.membrane hs).topPigments y = (levelColouringEquiv w N t b).1)

include hP hoff hne hb ht in
/-- **The arcs of a coloured step.** -/
theorem hasArcs_step (i j : Fin N) :
    SlabFoam.HasArcs y i j (stepArcs w N c s t a.1 i j) := by
  have hab := levels_eq_of_membrane hoff hb ht
  have key := fun e => (diagram w).step_circleEdge_iff y (membranePigment_eq hoff hne hb ht) hP
    (i := i) (j := j) e
  simp only [hb, ht, pieceColour_levelColouringEquiv, hab] at key
  refine ⟨fun u hu => ?_, fun v v' h => ?_⟩
  · rcases (key _).1 ⟨u, hu, rfl⟩ with ⟨p, e, hp⟩ | ⟨p, e, hp⟩ | ⟨x, hx, e, hp⟩
    · exact ⟨_, _, .lower p hp, e⟩
    · exact ⟨_, _, .upper p hp, e.trans Sym2.eq_swap⟩
    · exact ⟨_, _, .side _ _ ⟨x, hx, rfl, hp⟩, e⟩
  · refine (key s(v, v')).2 ?_
    cases h with
    | lower p hp => exact Or.inl ⟨p, rfl, hp⟩
    | upper p hp => exact Or.inr (Or.inl ⟨p, Sym2.eq_swap, hp⟩)
    | side p q hpq =>
      obtain ⟨x, hx, e, hp⟩ := hpq
      exact Or.inr (Or.inr ⟨x, hx, congrArg (Sym2.map fun z => (z, (1 / 2 : ℝ))) e.symm, hp⟩)

include hoff hne hb ht in
/-- Every arc of a step leads to a level. -/
theorem exit_stepArcs {i j : Fin N} (hij : i ≠ j) {v v' : (ℝ × ℝ) × ℝ}
    (h : stepArcs w N c s t a.1 i j v v') :
    ∃ z, (z.2 = 0 ∨ z.2 = 1) ∧ Relation.EqvGen (stepArcs w N c s t a.1 i j) v z := by
  have hab := levels_eq_of_membrane hoff hb ht
  obtain ⟨hkeep, -⟩ := straight_of_levels_eq hne hab
  refine SlabFoam.exists_plane_of_stepArc (fun p q ⟨x, hx, e, hp⟩ => ⟨p, ?_, .refl _⟩) h
  obtain ⟨rfl, hpos⟩ := (parted_piecesOn_iff hab hne hx).1 hp
  have hcases : ∀ z : Bool, let x := a.1 (if z then c.succ else c.castSucc)
      x (lo w c) = j ∧ x (hi w c) = i ∨ x (lo w c) = i ∧ x (hi w c) = j := fun z => by
    simp only [isPositiveAt_iff] at hpos
    cases z <;> simp only [if_true, Bool.false_eq_true, if_false, hkeep] <;> exact hpos
  have hpe : ∃ z : Bool, p = eventPoint w (c, z) := by
    rcases Sym2.eq_iff.1 e with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact ⟨false, h₁.symm.trans (ptPos_ladderPt w c 4).symm⟩
    · exact ⟨true, h₂.symm.trans (ptPos_ladderPt w c 7).symm⟩
  obtain ⟨z, rfl⟩ := hpe
  rcases Bool.eq_false_or_eq_true (wide w t c) with hwt | hwt
  · exact Or.inr (hab ▸ parted_piecesAt_eventPoint b hwt z hij (hab ▸ hcases z))
  · exact Or.inl (parted_piecesAt_eventPoint a (by simpa [hwt] using hne) z hij (hcases z))

variable {i j : Fin N} (hij : i ≠ j)

/-- The events of a coloured resolution are points at which the pigments part. -/
theorem parted_of_mem_colouringEvents {r : (diagram w).State} (x : LevelColouring w N r)
    (hij : i ≠ j) {e : Bool × Fin w.length × Bool} (he : e ∈ colouringEvents w N r x i j) :
    Parted ((diagram w).piecesAt (pieceColour w N r x.1) (eventPoint w e.2)) i j := by
  obtain ⟨f, d, f'⟩ := e
  obtain ⟨rfl, hd, hpos⟩ := (mem_levelEvents_choicesOf i j hij (letter_lt w)
    (fun l => (isStep_iff w N r l _ _).2 (x.2.2 l)) f f' d).1 he
  refine parted_piecesAt_eventPoint x hd f' hij (Or.inl ?_)
  cases f' <;> simpa using (isPositiveAt_iff d _).1 hpos

include hoff hb ht hij in
/-- An event of both resolutions is joined to itself. -/
theorem eqvGen_stepArcs_event {e : Bool × Fin w.length × Bool}
    (he : e ∈ colouringEvents w N s a i j) (he' : e ∈ colouringEvents w N t b i j) :
    Relation.EqvGen (stepArcs w N c s t a.1 i j) (eventPoint w e.2, 0) (eventPoint w e.2, 1) :=
  SlabFoam.eqvGen_stepArc_lower_upper (parted_of_mem_colouringEvents a hij he)
    (levels_eq_of_membrane hoff hb ht ▸ parted_of_mem_colouringEvents b hij he') (.refl _)

include hoff hne hb ht in
/-- The two ends of the thick edge are joined by the side of the square. -/
theorem eqvGen_square_side (hpos : IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc)) :
    Relation.EqvGen (fun p q => ∃ x, (diagram w).IsSquarePiece c x ∧
      s((diagram w).pieceTail x, (diagram w).pieceHead x) = s(p, q) ∧
      Parted ((diagram w).piecesOn (pieceColour w N s a.1) (pieceColour w N t a.1)
        (a.1 c.castSucc (lo w c)) x) i j) (eventPoint w (c, false)) (eventPoint w (c, true)) := by
  refine .rel _ _ ⟨.inr (c, 2), ⟨2, by simp, rfl⟩, ?_,
    (parted_piecesOn_iff (levels_eq_of_membrane hoff hb ht) hne ⟨2, by simp, rfl⟩).2
      ⟨rfl, Or.inl hpos⟩⟩
  exact congrArg₂ (fun p q => s(p, q)) (ptPos_ladderPt w c 4).symm (ptPos_ladderPt w c 7).symm

variable (hsf : FoamBetween.IsFillable (levelColouringEquiv w N s a).1)
  (htf : FoamBetween.IsFillable (levelColouringEquiv w N t b).1)

include hP hoff hne hb ht hij hsf htf in
/-- **The unit.**  The circles with the references and the change of the gauges are odd exactly
if a pair is born. -/
theorem even_circles_membrane_unit (hu : wide w s c = false) :
    Even ((y.openCircleCount i j (levelRefs w N s a i j) (levelRefs w N t b i j) : ℤ) +
      (levelRefs w N s a i j).card +
      (choiceGauge i j (labelledWord w t) (b.1 0) (choicesOf (wide w t) b.1) -
        choiceGauge i j (labelledWord w s) (a.1 0) (choicesOf (wide w s) a.1)) +
      if IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) then 1 else 0) := by
  have hab := levels_eq_of_membrane hoff hb ht
  have hv : wide w t c = true := by simpa [hu] using hne
  obtain ⟨P', Q', h, h'⟩ := colouringEvents_step hoff hu hv hab.symm hij
  refine even_circles_unit hoff hu hv hab.symm ((congrArg FoamBetween.IsFillable hb).mpr hsf)
    ((congrArg FoamBetween.IsFillable ht).mpr htf) (hasArcs_step hP hoff hne hb ht i j)
    (fun v v' hvv => exit_stepArcs hoff hne hb ht hij (v := v) (v' := v') hvv) hij
    (isEventLevel_bottom (W := (FoamBetween.membrane hs).toSlab) hb hij)
    (isEventLevel_top (W := (FoamBetween.membrane hs).toSlab) ht hij)
    (fun e he => eqvGen_stepArcs_event hoff hb ht hij he ?_) fun hpos => ?_
  · rw [h, List.mem_append] at he
    rw [h']
    simp only [List.mem_append]
    tauto
  · exact SlabFoam.eqvGen_stepArc_upper_upper
      (hab ▸ parted_of_mem_colouringEvents b hij (e := (false, c, false))
        (by rw [h', if_pos hpos]; simp))
      (hab ▸ parted_of_mem_colouringEvents b hij (e := (true, c, true))
        (by rw [h', if_pos hpos]; simp))
      (eqvGen_square_side hoff hne hb ht hpos)

include hP hoff hne hb ht hij hsf htf in
/-- **The counit.**  The circles with the references and the change of the gauges are even. -/
theorem even_circles_membrane_counit (hu : wide w t c = false) :
    Even ((y.openCircleCount i j (levelRefs w N s a i j) (levelRefs w N t b i j) : ℤ) +
      (levelRefs w N s a i j).card +
      (choiceGauge i j (labelledWord w t) (b.1 0) (choicesOf (wide w t) b.1) -
        choiceGauge i j (labelledWord w s) (a.1 0) (choicesOf (wide w s) a.1))) := by
  have hab := levels_eq_of_membrane hoff hb ht
  have hoff' : ∀ d, d ≠ c → wide w s d = wide w t d := fun d hd => (hoff d hd).symm
  have hv : wide w s c = true := by simpa [hu] using hne
  obtain ⟨P', Q', h, h'⟩ := colouringEvents_step hoff' hu hv hab hij
  refine even_circles_counit hoff' hu hv hab ((congrArg FoamBetween.IsFillable hb).mpr hsf)
    ((congrArg FoamBetween.IsFillable ht).mpr htf) (hasArcs_step hP hoff hne hb ht i j)
    (fun v v' hvv => exit_stepArcs hoff hne hb ht hij (v := v) (v' := v') hvv) hij
    (isEventLevel_bottom (W := (FoamBetween.membrane hs).toSlab) hb hij)
    (isEventLevel_top (W := (FoamBetween.membrane hs).toSlab) ht hij)
    (fun e he => eqvGen_stepArcs_event hoff hb ht hij ?_ he) fun hpos => ?_
  · rw [h, List.mem_append] at he
    rw [h']
    simp only [List.mem_append]
    tauto
  · exact SlabFoam.eqvGen_stepArc_lower_lower
      (parted_of_mem_colouringEvents a hij (e := (false, c, false))
        (by rw [h', if_pos hpos]; simp))
      (parted_of_mem_colouringEvents a hij (e := (true, c, true))
        (by rw [h', if_pos hpos]; simp))
      (eqvGen_square_side hoff hne hb ht (hab ▸ hpos))

end BraidDrawing

end GlFoam
