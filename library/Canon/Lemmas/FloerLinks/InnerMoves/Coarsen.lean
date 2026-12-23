/-
Positions of a cut diagram with the segments outside a disc joined again.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Inside

/-!
# Coarser positions

When the corners of a cut diagram move inside a disc, those on segments outside standing still,
the pieces of the segments outside may be joined again: the diagram cut in the disc alone is in
position at the same points, and agrees with the first diagram outside the disc.

## Main definitions

* `FloerLinks.InnerMoves.coarse`: the points of the coarser pieces.
* `FloerLinks.InnerMoves.MovesInside`: the corners move inside the disc.

## Main results

* `FloerLinks.InnerMoves.MovesInside.isPosition_coarse`: the coarser position.
* `FloerLinks.InnerMoves.MovesInside.agreeOutside`: it agrees outside.
* `FloerLinks.InnerMoves.MovesInside.touchesRimAtEnds`: it reaches the rim at ends.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

variable {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- The point of a piece of the cuts in the disc: that of the piece at the same start. -/
def coarse (U : Set (ℝ × ℝ)) (hS : IsCuts D S) (T : Fin (cutPieces D S).card → ℝ × ℝ)
    (P : Fin (cutPieces D (innerCuts D U S)).card) : ℝ × ℝ :=
  T (pieceFrom (parent P) (start P)
    (innerCuts_subset hS _ ((isCuts_innerCuts hS).piece_spec P).1)
    ((isCuts_innerCuts hS).piece_spec P).2.2.1.ne)

/-- The corners of the cut diagram are in position at `T`, each stands still or lies inside the
disc, and those at segments outside stand still. -/
structure MovesInside (D : DrawnDiagram) (U : Set (ℝ × ℝ)) {S : Fin D.numEdges → Finset ℝ}
    (hS : IsCuts D S) (T : Fin (cutPieces D S).card → ℝ × ℝ) : Prop where
  /-- A position. -/
  position : IsPosition (cutDiagram D S hS) T
  /-- Corners stand still or lie inside. -/
  mem : ∀ q, T q ∈ interior U ∨ T q = point D (parent q) (start q)
  /-- Corners at segments outside stand still. -/
  still : ∀ q, ¬InDisc D U (parent q) → T q = point D (parent q) (start q) ∧
    T ((cutDiagram D S hS).succEdge q) = point D (parent q) (stop q)

/-- The corners of a crossing of a cut diagram. -/
theorem corners_cutDiagram (hS : IsCuts D S) (c : Fin D.numCrossings) :
    corners (cutDiagram D S hS) c = pieceCorners hS c := by
  change ({point D (parent (hS.overPiece c)) (start (hS.overPiece c)),
    point D (parent (hS.overPiece c)) (stop (hS.overPiece c)),
    point D (parent (hS.underPiece c)) (start (hS.underPiece c)),
    point D (parent (hS.underPiece c)) (stop (hS.underPiece c))} : Set (ℝ × ℝ)) = _
  rw [hS.parent_overPiece, hS.parent_underPiece]
  rfl

/-- The piece of a crossing is found at the same start. -/
theorem crossing_piece (hS : IsCuts D S) {c : Fin D.numCrossings}
    {q : Fin (cutPieces D S).card} {P : Fin (cutPieces D (innerCuts D U S)).card}
    (hp : parent q = parent P) (hs : start q = start P) (hl : stop q = stop P) :
    (hS.overPiece c = q ↔ (isCuts_innerCuts (U := U) hS).overPiece c = P) ∧
      (hS.underPiece c = q ↔ (isCuts_innerCuts (U := U) hS).underPiece c = P) := by
  have hC := isCuts_innerCuts (U := U) hS
  refine ⟨⟨fun h => (hC.eq_overPiece ?_ ?_).symm, fun h => (hS.eq_overPiece ?_ ?_).symm⟩,
    ⟨fun h => (hC.eq_underPiece ?_ ?_).symm, fun h => (hS.eq_underPiece ?_ ?_).symm⟩⟩
  · rw [← hp, ← h, hS.parent_overPiece]
  · rw [← hs, ← hl, ← h]
    exact Ioo_subset_Icc_self (hS.overParam_mem_Ioo c)
  · rw [hp, ← h, hC.parent_overPiece]
  · rw [hs, hl, ← h]
    exact Ioo_subset_Icc_self (hC.overParam_mem_Ioo c)
  · rw [← hp, ← h, hS.parent_underPiece]
  · rw [← hs, ← hl, ← h]
    exact Ioo_subset_Icc_self (hS.underParam_mem_Ioo c)
  · rw [hp, ← h, hC.parent_underPiece]
  · rw [hs, hl, ← h]
    exact Ioo_subset_Icc_self (hC.underParam_mem_Ioo c)

/-- The quadrilateral of a crossing outside misses the interior. -/
theorem IsInner.notMem_interior_hull (H : IsInner D U m) (hS : IsCuts D S)
    {c : Fin D.numCrossings} (hc : (c : ℕ) < m) {z : ℝ × ℝ}
    (hz : z ∈ convexHull ℝ (pieceCorners hS c)) : z ∉ interior U := fun h =>
  eq_empty_iff_forall_notMem.1 (H.fits.2.2.1 c hc) z ⟨hS.hull_subset c hz, h⟩

namespace MovesInside

variable {hS : IsCuts D S} {T : Fin (cutPieces D S).card → ℝ × ℝ} (M : MovesInside D U hS T)
include M

/-- The moved piece of a segment in the disc, or of one outside, which stands still. -/
theorem segment_cases (P : Fin (cutPieces D (innerCuts D U S)).card) :
    (InDisc D U (parent P) ∧ ∃ q, parent q = parent P ∧ start q = start P ∧ stop q = stop P ∧
      coarse U hS T P = T q ∧
      coarse U hS T ((cutDiagram D _ (isCuts_innerCuts hS)).succEdge P) =
        T ((cutDiagram D S hS).succEdge q)) ∨
    (¬InDisc D U (parent P) ∧ coarse U hS T P = point D (parent P) (start P) ∧
      coarse U hS T ((cutDiagram D _ (isCuts_innerCuts hS)).succEdge P) =
        point D (parent P) (stop P)) := by
  have hC := isCuts_innerCuts (U := U) hS
  have key : ∀ q, parent q = parent P → stop q = stop P →
      coarse U hS T ((cutDiagram D _ hC).succEdge P) =
        T ((cutDiagram D S hS).succEdge q) := fun q hp hl => by
    refine congrArg T (hS.start_injective ?_)
    have e₁ := (cutDiagram D S hS).tail_succEdge q
    have e₂ := (cutDiagram D _ hC).tail_succEdge P
    change point D (parent _) (start _) = point D (parent q) (stop q) at e₁
    change point D (parent _) (start _) = point D (parent P) (stop P) at e₂
    rw [parent_pieceFrom, start_pieceFrom, e₁, hp, hl]
    exact e₂
  obtain ⟨hm, -, h1, -⟩ := hC.piece_spec P
  by_cases he : InDisc D U (parent P)
  · have hp : parent (pieceFrom (parent P) (start P) (innerCuts_subset hS _ hm) h1.ne) =
      parent P := parent_pieceFrom ..
    have hs : start (pieceFrom (parent P) (start P) (innerCuts_subset hS _ hm) h1.ne) =
      start P := start_pieceFrom ..
    have hstop : stop (pieceFrom (parent P) (start P) (innerCuts_subset hS _ hm) h1.ne) =
        stop P := by
      rw [stop, stop, hp, hs, innerCuts_of_inDisc he]
    exact .inl ⟨he, _, hp, hs, hstop, rfl, key _ hp hstop⟩
  · refine .inr ⟨he, ?_, ?_⟩
    · have := (M.still (pieceFrom (parent P) (start P) (innerCuts_subset hS _ hm) h1.ne)
        (by rw [parent_pieceFrom]; exact he)).1
      rw [parent_pieceFrom, start_pieceFrom] at this
      exact this
    · obtain ⟨q, hp, hq⟩ := exists_piece hS (parent P) (x := 1) (right_mem_Icc.2 zero_le_one)
      have hq1 : stop q = 1 := le_antisymm (hS.piece_spec q).2.2.2.2.2.1 hq.2
      have hP1 := (innerCuts_ends hS he).2
      rw [key q hp (hq1.trans hP1.symm), (M.still q (hp.symm ▸ he)).2, hp, hq1, hP1]

variable (H : IsInner D U m)
include H

/-- The ends of a piece in the disc stay in it, inside unless they stand still. -/
theorem ends_inDisc {q : Fin (cutPieces D S).card} (hq : InDisc D U (parent q)) :
    (T q ∈ U ∧ (T q ∉ interior U → T q = point D (parent q) (start q))) ∧
    T ((cutDiagram D S hS).succEdge q) ∈ U ∧
      (T ((cutDiagram D S hS).succEdge q) ∉ interior U →
        T ((cutDiagram D S hS).succEdge q) = point D (parent q) (stop q)) := by
  have hI := hS.Icc_subset q
  have hl := (hS.piece_spec q).2.2.2.2.1.le
  constructor
  · rcases M.mem q with h | h
    · exact ⟨interior_subset h, fun h' => absurd h h'⟩
    · exact ⟨h.symm ▸ H.point_mem hq (hI ⟨le_rfl, hl⟩), fun _ => h⟩
  · have e : point D (parent ((cutDiagram D S hS).succEdge q))
        (start ((cutDiagram D S hS).succEdge q)) = point D (parent q) (stop q) :=
      (cutDiagram D S hS).tail_succEdge q
    rcases M.mem ((cutDiagram D S hS).succEdge q) with h | h
    · exact ⟨interior_subset h, fun h' => absurd h h'⟩
    · rw [e] at h
      exact ⟨h.symm ▸ H.point_mem hq (hI ⟨hl, le_rfl⟩), fun _ => h⟩

/-- Off the interior a moved piece in the disc has only corners that stand still. -/
theorem eq_end_of_notMem {q : Fin (cutPieces D S).card} (hq : InDisc D U (parent q))
    {z : ℝ × ℝ} (hz : z ∈ segment ℝ (T q) (T ((cutDiagram D S hS).succEdge q)))
    (hzU : z ∉ interior U) :
    (z = T q ∧ z = point D (parent q) (start q)) ∨
      (z = T ((cutDiagram D S hS).succEdge q) ∧ z = point D (parent q) (stop q)) := by
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := M.ends_inDisc H hq
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with rfl | rfl | hz
  · exact .inl ⟨rfl, h₁' hzU⟩
  · exact .inr ⟨rfl, h₂' hzU⟩
  · exact absurd (H.strictConvex.openSegment_subset h₁ h₂
      (M.position.injective.ne (succEdge_ne (cutDiagram D S hS) q).symm) hz) hzU

/-- The moved corners of a crossing: those of the finer pieces inside, or the whole segments. -/
theorem corners_cases (c : Fin D.numCrossings) :
    (m ≤ (c : ℕ) ∧
      movedCorners (cutDiagram D _ (isCuts_innerCuts hS)) (coarse U hS T) c =
        movedCorners (cutDiagram D S hS) T c ∧
      movedCorners (cutDiagram D _ (isCuts_innerCuts hS)) (coarse U hS T) c ⊆ interior U) ∨
    ((c : ℕ) < m ∧ movedCorners (cutDiagram D _ (isCuts_innerCuts hS)) (coarse U hS T) c =
        pieceCorners (isCuts_innerCuts (U := U) hS) c) := by
  have hC := isCuts_innerCuts (U := U) hS
  have ho : (cutDiagram D _ hC).overEdge c = hC.overPiece c := rfl
  have hu : (cutDiagram D _ hC).underEdge c = hC.underPiece c := rfl
  have po := hC.parent_overPiece c
  have pu := hC.parent_underPiece c
  obtain ⟨io, iu⟩ := H.inDisc_crossing c
  rcases le_or_gt m (c : ℕ) with hc | hc
  · rcases M.segment_cases (hC.overPiece c) with ⟨-, q, hp, hs, hl, e₁, e₂⟩ | ⟨he, -, -⟩
    swap
    · exact absurd (io.2 hc) (po ▸ he)
    rcases M.segment_cases (hC.underPiece c) with ⟨-, q', hp', hs', hl', e₃, e₄⟩ | ⟨he, -, -⟩
    swap
    · exact absurd (iu.2 hc) (pu ▸ he)
    obtain rfl := (crossing_piece hS (c := c) hp hs hl).1.2 rfl
    obtain rfl := (crossing_piece hS (c := c) hp' hs' hl').2.2 rfl
    have heq : movedCorners (cutDiagram D _ hC) (coarse U hS T) c =
        movedCorners (cutDiagram D S hS) T c := by
      unfold movedCorners
      rw [ho, hu, e₁, e₂, e₃, e₄]
      rfl
    have hpc := H.pieceCorners_mem hS hc
    refine .inl ⟨hc, heq, heq ▸ ?_⟩
    have hm : ∀ q, point D (parent q) (start q) ∈ interior U → T q ∈ interior U := fun q h =>
      (M.mem q).elim id fun e => e.symm ▸ h
    have hm' : ∀ q, point D (parent q) (stop q) ∈ interior U →
        T ((cutDiagram D S hS).succEdge q) ∈ interior U := fun q h =>
      hm _ (by
        rw [show point D (parent ((cutDiagram D S hS).succEdge q))
          (start ((cutDiagram D S hS).succEdge q)) = point D (parent q) (stop q) from
            (cutDiagram D S hS).tail_succEdge q]
        exact h)
    have so := hS.parent_overPiece c
    have su := hS.parent_underPiece c
    rintro z (rfl | rfl | rfl | rfl)
    exacts [hm (hS.overPiece c) (hpc (by simp [pieceCorners, so])),
      hm' (hS.overPiece c) (hpc (by simp [pieceCorners, so])),
      hm (hS.underPiece c) (hpc (by simp [pieceCorners, su])),
      hm' (hS.underPiece c) (hpc (by simp [pieceCorners, su]))]
  · obtain ⟨-, e₁, e₂⟩ := (M.segment_cases (hC.overPiece c)).resolve_left
      fun h => absurd (io.1 (po ▸ h.1)) (not_le.2 hc)
    obtain ⟨-, e₃, e₄⟩ := (M.segment_cases (hC.underPiece c)).resolve_left
      fun h => absurd (iu.1 (pu ▸ h.1)) (not_le.2 hc)
    rw [po] at e₁ e₂
    rw [pu] at e₃ e₄
    refine .inr ⟨hc, ?_⟩
    unfold movedCorners pieceCorners
    rw [ho, hu, e₁, e₂, e₃, e₄]

/-- **The coarser position.** -/
theorem isPosition_coarse :
    IsPosition (cutDiagram D _ (isCuts_innerCuts hS)) (coarse U hS T) := by
  have hC := isCuts_innerCuts (U := U) hS
  have hT := M.position
  -- a piece outside against any other
  have hmix : ∀ {P Q : Fin (cutPieces D (innerCuts D U S)).card}, ¬InDisc D U (parent P) →
      P ≠ Q →
      (∀ c : Fin D.numCrossings, ¬(hC.overPiece c = P ∧ hC.underPiece c = Q) ∧
        ¬(hC.overPiece c = Q ∧ hC.underPiece c = P)) →
      movedSegment (cutDiagram D _ hC) (coarse U hS T) P ∩
          movedSegment (cutDiagram D _ hC) (coarse U hS T) Q ⊆
        ({coarse U hS T P, coarse U hS T
            ((cutDiagram D _ hC).succEdge P)} : Set (ℝ × ℝ)) ∩
          {coarse U hS T Q, coarse U hS T ((cutDiagram D _ hC).succEdge Q)} := by
    intro P Q he hne hc
    obtain ⟨-, e₁, e₂⟩ := (M.segment_cases P).resolve_left fun h => he h.1
    rcases M.segment_cases Q with ⟨hQ, q, hp, hs, hl, e₃, e₄⟩ | ⟨-, e₃, e₄⟩
    · unfold movedSegment
      rw [e₁, e₂, e₃, e₄]
      rintro z ⟨hz, hz'⟩
      have hzU : z ∉ interior U := by
        refine H.notMem_interior he ?_
        rw [segment_point (hC.piece_spec P).2.2.2.2.1.le] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact mem_segment_iff.2 ⟨y, hC.Icc_subset P hy, rfl⟩
      have hend := M.eq_end_of_notMem H (hp ▸ hQ) hz' hzU
      rw [hp, hs, hl] at hend
      have hzQ : z ∈ segment ℝ (point D (parent Q) (start Q)) (point D (parent Q) (stop Q)) := by
        rcases hend with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      refine ⟨((cutDiagram D _ hC).meet P Q hne hc ⟨hz, hzQ⟩).1, ?_⟩
      rcases hend with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    · unfold movedSegment
      rw [e₁, e₂, e₃, e₄]
      exact (cutDiagram D _ hC).meet P Q hne hc
  refine ⟨fun P P' h => ?_, fun (c : Fin D.numCrossings) => ?_, fun P Q hne hc => ?_,
    fun (c : Fin D.numCrossings) Q ho hu => ?_, fun (c d : Fin D.numCrossings) hne => ?_⟩
  · have h' := hT.injective (show T _ = T _ from h)
    exact piece_ext (by simpa using congrArg parent h') (by simpa using congrArg start h')
  · rw [show (cutDiagram D _ hC).overEdge c = hC.overPiece c from rfl,
      show (cutDiagram D _ hC).underEdge c = hC.underPiece c from rfl]
    rcases M.segment_cases (hC.overPiece c) with ⟨he, q, hp, hs, hl, e₁, e₂⟩ | ⟨he, e₁, e₂⟩ <;>
      rcases M.segment_cases (hC.underPiece c) with
        ⟨he', q', hp', hs', hl', e₃, e₄⟩ | ⟨he', e₃, e₄⟩ <;>
      rw [hC.parent_overPiece] at he <;> rw [hC.parent_underPiece] at he' <;>
      rw [(H.inDisc_crossing c).1] at he <;> rw [(H.inDisc_crossing c).2] at he'
    · obtain rfl := (crossing_piece hS (c := c) hp hs hl).1.2 rfl
      obtain rfl := (crossing_piece hS (c := c) hp' hs' hl').2.2 rfl
      rw [e₁, e₂, e₃, e₄]
      exact hT.crosses c
    · exact absurd he he'
    · exact absurd he' he
    · rw [e₁, e₂, e₃, e₄]
      exact (cutDiagram D _ hC).crosses c
  · rcases M.segment_cases P with ⟨-, q, hp, hs, hl, e₁, e₂⟩ | ⟨he, -, -⟩
    swap
    · exact hmix he hne hc
    rcases M.segment_cases Q with ⟨-, q', hp', hs', hl', e₃, e₄⟩ | ⟨he, -, -⟩
    swap
    · rw [inter_comm, inter_comm (insert (coarse U hS T P) _)]
      exact hmix he (Ne.symm hne) fun c => ⟨(hc c).2, (hc c).1⟩
    unfold movedSegment
    rw [e₁, e₂, e₃, e₄]
    refine hT.meet q q' (fun h => hne (piece_ext ?_ ?_)) fun c => ?_
    · rw [← hp, h, hp']
    · rw [← hs, h, hs']
    · obtain ⟨i₁, i₂⟩ := crossing_piece hS (c := c) hp hs hl
      obtain ⟨i₃, i₄⟩ := crossing_piece hS (c := c) hp' hs' hl'
      exact ⟨fun h => (hc c).1 ⟨i₁.1 h.1, i₄.1 h.2⟩, fun h => (hc c).2 ⟨i₃.1 h.1, i₂.1 h.2⟩⟩
  · unfold movedSegment
    rcases M.corners_cases H c with ⟨-, hcor, hcU⟩ | ⟨hc, hcor⟩ <;>
      rcases M.segment_cases Q with ⟨hQ, q, hp, hs, hl, e₁, e₂⟩ | ⟨hQ, e₁, e₂⟩
    · rw [hcor, e₁, e₂]
      exact hT.quad_edge c q (fun h => ho ((crossing_piece hS hp hs hl).1.1 h.symm).symm)
        fun h => hu ((crossing_piece hS hp hs hl).2.1 h.symm).symm
    · rw [e₁, e₂]
      rintro z ⟨hz, hz'⟩
      refine absurd (convexHull_min hcU H.strictConvex.convex.interior hz)
        (H.notMem_interior hQ ?_)
      obtain ⟨h0, h1⟩ := innerCuts_ends hS hQ
      rwa [h0, h1, point_zero, point_one] at hz'
    · rw [hcor, e₁, e₂]
      rintro z ⟨hz, hz'⟩
      have hend := M.eq_end_of_notMem H (hp ▸ hQ) hz' (H.notMem_interior_hull hC hc hz)
      rw [hp, hs, hl] at hend
      have hzQ : z ∈ segment ℝ (point D (parent Q) (start Q)) (point D (parent Q) (stop Q)) := by
        rcases hend with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      rw [← corners_cutDiagram hC c] at hz ⊢
      refine ⟨((cutDiagram D _ hC).quad_edge c Q ho hu ⟨hz, hzQ⟩).1, ?_⟩
      rcases hend with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    · rw [hcor, e₁, e₂]
      rw [← corners_cutDiagram hC c]
      exact (cutDiagram D _ hC).quad_edge c Q ho hu
  · rcases M.corners_cases H c with ⟨-, hcor, hcU⟩ | ⟨hc, hcor⟩ <;>
      rcases M.corners_cases H d with ⟨-, hdor, hdU⟩ | ⟨hd, hdor⟩
    · rw [hcor, hdor]
      exact hT.quad_quad c d hne
    · rw [hdor]
      exact fun z hz => absurd (convexHull_min hcU H.strictConvex.convex.interior hz.1)
        (H.notMem_interior_hull hC hd hz.2)
    · rw [hcor]
      exact fun z hz => absurd (convexHull_min hdU H.strictConvex.convex.interior hz.2)
        (H.notMem_interior_hull hC hc hz.1)
    · rw [hcor, hdor]
      rw [← corners_cutDiagram hC c, ← corners_cutDiagram hC d]
      exact (cutDiagram D _ hC).quad_quad c d hne

/-- A piece in the disc stays in it. -/
theorem inDisc_coarse_iff (P : Fin (cutPieces D (innerCuts D U S)).card) :
    InDisc (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS T)
      (M.isPosition_coarse H)) U P ↔ InDisc D U (parent P) := by
  change coarse U hS T P ∈ U ∧ coarse U hS T _ ∈ U ↔ _
  rcases M.segment_cases P with ⟨he, q, hp, -, -, e₁, e₂⟩ | ⟨he, e₁, e₂⟩
  · obtain ⟨⟨h₁, -⟩, h₂, -⟩ := M.ends_inDisc H (hp ▸ he)
    rw [e₁, e₂]
    exact ⟨fun _ => he, fun _ => ⟨h₁, h₂⟩⟩
  · obtain ⟨h0, h1⟩ := innerCuts_ends hS he
    rw [e₁, e₂, h0, h1, point_zero, point_one]
    rfl

/-- **It agrees with the diagram outside.** -/
theorem agreeOutside :
    AgreeOutside (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS T)
      (M.isPosition_coarse H)) D U m := by
  have hC := isCuts_innerCuts (U := U) hS
  obtain ⟨hU, hcpt, hne, hu, -, hf, -⟩ := H.agree
  set X := reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS T)
    (M.isPosition_coarse H)
  have hout : ∀ {P : Fin (cutPieces D (innerCuts D U S)).card}, ¬InDisc D U (parent P) →
      X.tail P = D.tail (parent P) ∧ X.head P = D.head (parent P) := fun {P} hP => by
    obtain ⟨-, e₁, e₂⟩ := (M.segment_cases P).resolve_left fun h => hP h.1
    obtain ⟨h0, h1⟩ := innerCuts_ends hS hP
    exact ⟨e₁.trans (h0 ▸ point_zero _), e₂.trans (h1 ▸ point_one _)⟩
  have hcross : ∀ c : Fin D.numCrossings, (c : ℕ) < m →
      (X.tail (X.overEdge c) = D.tail (D.overEdge c) ∧
        X.head (X.overEdge c) = D.head (D.overEdge c)) ∧
      X.tail (X.underEdge c) = D.tail (D.underEdge c) ∧
        X.head (X.underEdge c) = D.head (D.underEdge c) := fun c hc => by
    have h₁ := hout (P := hC.overPiece c)
      (by rw [hC.parent_overPiece, (H.inDisc_crossing c).1]; omega)
    have h₂ := hout (P := hC.underPiece c)
      (by rw [hC.parent_underPiece, (H.inDisc_crossing c).2]; omega)
    rw [hC.parent_overPiece] at h₁
    rw [hC.parent_underPiece] at h₂
    exact ⟨h₁, h₂⟩
  refine ⟨hU, hcpt, hne, fun P => hu (parent P), hu, ⟨hf.1, fun P => ?_, fun c hc => ?_,
    fun c hc => ?_⟩, hf, ?_, fun c c' he hc => ?_⟩
  · by_cases hP : InDisc D U (parent P)
    · exact .inl ((M.inDisc_coarse_iff H P).2 hP)
    · rw [(hout hP).1, (hout hP).2]
      exact .inr ((hf.2.1 _).resolve_left hP)
  · obtain ⟨⟨a, b⟩, a', b'⟩ := hcross c hc
    unfold corners
    rw [a, b, a', b']
    exact hf.2.2.1 c hc
  · exact ⟨(M.inDisc_coarse_iff H (hC.overPiece c)).2
      ((congrArg (InDisc D U) (hC.parent_overPiece c)).mpr ((H.inDisc_crossing c).1.2 hc)),
      (M.inDisc_coarse_iff H (hC.underPiece c)).2
      ((congrArg (InDisc D U) (hC.parent_underPiece c)).mpr ((H.inDisc_crossing c).2.2 hc))⟩
  · ext x
    constructor
    · rintro ⟨P, hP, rfl⟩
      have hP' := fun h => hP ((M.inDisc_coarse_iff H P).2 h)
      exact ⟨parent P, hP', by rw [(hout hP').1, (hout hP').2]⟩
    · rintro ⟨e, he, rfl⟩
      set P := pieceFrom e 0 (hC.zero_mem e) zero_ne_one with hPdef
      have hP : parent P = e := parent_pieceFrom ..
      refine ⟨P, fun h => he (hP ▸ (M.inDisc_coarse_iff H P).1 h), ?_⟩
      rw [(hout (hP ▸ he)).1, (hout (hP ▸ he)).2, hP]
  · obtain rfl : c = c' := Fin.ext he
    obtain ⟨⟨a, b⟩, a', b'⟩ := hcross c hc
    exact ⟨a, b, a', b'⟩

/-- **It reaches the rim at ends alone.** -/
theorem touchesRimAtEnds :
    TouchesRimAtEnds (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS T)
      (M.isPosition_coarse H)) U := by
  have hC := isCuts_innerCuts (U := U) hS
  intro (P : Fin (cutPieces D (innerCuts D U S)).card) hP
  replace hP := (M.inDisc_coarse_iff H P).1 hP
  obtain ⟨-, q, hp, hs, hl, e₁, e₂⟩ := (M.segment_cases P).resolve_right fun h => h.1 hP
  obtain ⟨⟨-, h₁⟩, -, h₂⟩ := M.ends_inDisc H (hp ▸ hP)
  rw [hp, hs, ← e₁] at h₁
  rw [hp, hl, ← e₂] at h₂
  obtain ⟨-, h0, -, -, hlt, h1', -⟩ := hC.piece_spec P
  obtain ⟨r₁, r₂⟩ := H.rim (parent P) hP
  have hnew : ∀ {e}, ¬InDisc D U e → ∃ P', ¬InDisc
      (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS T)
        (M.isPosition_coarse H)) U P' ∧ coarse U hS T P' = D.tail e ∧
      coarse U hS T ((cutDiagram D _ hC).succEdge P') = D.head e := fun {e} he => by
    set P' := pieceFrom e 0 (hC.zero_mem e) zero_ne_one with hPdef
    have hP' : parent P' = e := parent_pieceFrom ..
    obtain ⟨-, a, b⟩ := (M.segment_cases P').resolve_left fun h => he (hP' ▸ h.1)
    obtain ⟨k0, k1⟩ := innerCuts_ends hS (hP' ▸ he : ¬InDisc D U (parent P'))
    rw [k0, hP', point_zero] at a
    rw [k1, hP', point_one] at b
    exact ⟨P', fun h => he (hP' ▸ (M.inDisc_coarse_iff H P').1 h), a, b⟩
  refine ⟨or_iff_not_imp_left.2 fun hn => ?_, or_iff_not_imp_left.2 fun hn => ?_⟩
  · change coarse U hS T P ∉ interior U at hn
    rcases h0.eq_or_lt with hz | hz
    · obtain ⟨e, he, heq⟩ := r₁.resolve_left (by rw [h₁ hn, ← hz, point_zero] at hn; exact hn)
      obtain ⟨P', hP', -, b⟩ := hnew he
      exact ⟨P', hP', b.trans (heq.trans ((h₁ hn).trans (hz ▸ point_zero _)).symm)⟩
    · exact absurd ((h₁ hn).symm ▸ H.point_mem_interior hP ⟨hz, hlt.trans_le h1'⟩) hn
  · change coarse U hS T ((cutDiagram D _ hC).succEdge P) ∉ interior U at hn
    rcases h1'.eq_or_lt with hz | hz
    · obtain ⟨e, he, heq⟩ := r₂.resolve_left (by rw [h₂ hn, hz, point_one] at hn; exact hn)
      obtain ⟨P', hP', a, -⟩ := hnew he
      exact ⟨P', hP', a.trans (heq.trans ((h₂ hn).trans (hz ▸ point_one _)).symm)⟩
    · exact absurd ((h₂ hn).symm ▸ H.point_mem_interior hP ⟨h0.trans_lt hlt, hz⟩) hn

end MovesInside

end FloerLinks.InnerMoves
