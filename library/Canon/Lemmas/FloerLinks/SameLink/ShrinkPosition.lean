/-
The moving corners while crossings shrink are in position.
-/
import Canon.Lemmas.FloerLinks.SameLink.Reposition
import Canon.Lemmas.FloerLinks.SameLink.Short
import Canon.Lemmas.FloerLinks.SameLink.ShrinkTrack

/-!
# Positions of shrinking crossings

At a thin size the segments of crossings are cut close to their ends.  At each time the starts of
the pieces, moved to the ends of the tracks, are in position; at the time zero they are where the
cuts are.

## Main definitions

* `FloerLinks.SameLink.shrunkPoint`: the place of a cut at a time.

## Main results

* `FloerLinks.SameLink.IsThin.isShort`: the cuts are short.
* `FloerLinks.SameLink.IsThin.isPosition`: the moved starts are in position.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {κ t : ℝ}

open Classical in
/-- Where the straight parts meet before a segment. -/
def junction (D : DrawnDiagram) (κ t : ℝ) (e : Fin D.numEdges) : ℝ × ℝ :=
  if D.IsPlain e then point D e (lowEnd D κ t e)
  else point D (D.succEdge.symm e) (highEnd D κ t (D.succEdge.symm e))

open Classical in
/-- The place at the time `t` of the cut `x` of the segment `e`. -/
def shrunkPoint (D : DrawnDiagram) (κ t : ℝ) (e : Fin D.numEdges) (x : ℝ) : ℝ × ℝ :=
  if x = 0 then junction D κ t e else if x = 1 then junction D κ t (D.succEdge e)
  else if x = lowEnd D κ 0 e then point D e (lowEnd D κ t e) else point D e (highEnd D κ t e)

/-- The segment that holds a track before the crossings shrink. -/
def trackEdge : Track D → Fin D.numEdges :=
  Sum.elim id CrossingEnd.edge

/-- Where a track begins before the crossings shrink. -/
def trackFrom (D : DrawnDiagram) (κ : ℝ) : Track D → ℝ
  | .inl e => lowEnd D κ 0 e
  | .inr h => bif h.2 then highEnd D κ 0 h.edge else 0

/-- Where a track stops before the crossings shrink. -/
def trackTo (D : DrawnDiagram) (κ : ℝ) : Track D → ℝ
  | .inl e => highEnd D κ 0 e
  | .inr h => bif h.2 then 1 else lowEnd D κ 0 h.edge

/-- Before they shrink, the straight parts of segments of crossings are off the ends. -/
theorem ends_zero_of_not_isPlain {e : Fin D.numEdges} (he : ¬D.IsPlain e) :
    lowEnd D κ 0 e = κ ∧ highEnd D κ 0 e = 1 - κ := by
  simp [lowEnd, highEnd, he]

/-- Before they shrink, the straight parts of plain segments are whole. -/
theorem ends_zero_of_isPlain {e : Fin D.numEdges} (he : D.IsPlain e) :
    lowEnd D κ 0 e = 0 ∧ highEnd D κ 0 e = 1 := by
  simp [lowEnd, highEnd, he]

namespace IsThin

variable (hκ : IsThin D κ)
include hκ

/-- The cuts at the time zero. -/
theorem isCuts_zero : IsCuts D (straightCuts D κ 0) := hκ.isCuts (left_mem_Icc.2 zero_le_one)

/-- The cuts at the time zero are short. -/
theorem isShort : IsShort D (straightCuts D κ 0) := by
  refine { toIsCuts := hκ.isCuts_zero, plain := fun e he => ?_, over := fun c => ?_,
           under := fun c => ?_ }
  · obtain ⟨h₁, h₂⟩ := ends_zero_of_isPlain (κ := κ) he
    simp [straightCuts, h₁, h₂]
  all_goals have hlt := hκ.lt_half
  · obtain ⟨h₁, h₂⟩ := ends_zero_of_not_isPlain (κ := κ)
      (CrossingEnd.not_isPlain_edge (D := D) (.inl c, true))
    obtain ⟨h₃, h₄⟩ := hκ.param (.inl c, true)
    exact ⟨κ, 1 - κ, hκ.pos, h₃, h₄, by linarith [hκ.pos], by
      rw [straightCuts]
      exact congrArg₂ (fun a b : ℝ => ({0, a, b, 1} : Finset ℝ)) h₁ h₂⟩
  · obtain ⟨h₁, h₂⟩ := ends_zero_of_not_isPlain (κ := κ)
      (CrossingEnd.not_isPlain_edge (D := D) (.inr c, true))
    obtain ⟨h₃, h₄⟩ := hκ.param (.inr c, true)
    exact ⟨κ, 1 - κ, hκ.pos, h₃, h₄, by linarith [hκ.pos], by
      rw [straightCuts]
      exact congrArg₂ (fun a b : ℝ => ({0, a, b, 1} : Finset ℝ)) h₁ h₂⟩

/-- A track starts before it stops, with no cut between. -/
theorem track_bounds (i : Track D) :
    trackFrom D κ i ∈ straightCuts D κ 0 (trackEdge i) ∧
      trackTo D κ i ∈ straightCuts D κ 0 (trackEdge i) ∧ trackFrom D κ i < trackTo D κ i ∧
      trackTo D κ i ≤ 1 ∧
      ∀ z ∈ straightCuts D κ 0 (trackEdge i), z ≤ trackFrom D κ i ∨ trackTo D κ i ≤ z := by
  have := hκ.pos
  have := hκ.lt_half
  obtain ⟨h₁, h₂, h₃⟩ := hκ.ends_mem (left_mem_Icc.2 zero_le_one) (trackEdge i)
  rcases i with e | ⟨x, _ | _⟩
  · simp only [trackFrom, trackTo, trackEdge, straightCuts, Sum.elim_inl, id_eq,
      Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃ ⊢
    refine ⟨by simp, by simp, h₂, h₃, ?_⟩
    rintro z (rfl | rfl | rfl | rfl)
    exacts [.inl h₁, .inl le_rfl, .inr le_rfl, .inr h₃]
  all_goals
    obtain ⟨e₁, e₂⟩ := ends_zero_of_not_isPlain (κ := κ)
      (CrossingEnd.not_isPlain_edge (D := D) (x, true))
    simp only [trackFrom, trackTo, trackEdge, straightCuts, Sum.elim_inr, Bool.cond_true,
      Bool.cond_false, CrossingEnd.edge, Finset.mem_insert, Finset.mem_singleton] at e₁ e₂ ⊢
    rw [e₁, e₂]
  · refine ⟨by simp, by simp, by linarith, by linarith, ?_⟩
    rintro z (rfl | rfl | rfl | rfl)
    exacts [.inl le_rfl, .inr le_rfl, .inr (by linarith), .inr (by linarith)]
  · refine ⟨by simp, by simp, by linarith, le_rfl, ?_⟩
    rintro z (rfl | rfl | rfl | rfl)
    exacts [.inl (by linarith), .inl (by linarith), .inl le_rfl, .inr le_rfl]

/-- A piece from the start of a track stops where the track stops. -/
theorem stop_eq {q : Fin (cutPieces D (straightCuts D κ 0)).card} {i : Track D}
    (hp : parent q = trackEdge i) (hs : start q = trackFrom D κ i) :
    stop q = trackTo D κ i := by
  obtain ⟨-, hm, hl, h1, hb⟩ := hκ.track_bounds i
  rw [stop, hp, hs]
  exact nextCut_eq (hκ.isCuts_zero.one_mem _) hm hl (hl.trans_le h1) hb

/-- Every track starts a piece. -/
theorem exists_piece_track (i : Track D) :
    ∃ q : Fin (cutPieces D (straightCuts D κ 0)).card,
      parent q = trackEdge i ∧ start q = trackFrom D κ i := by
  obtain ⟨hm, -, hl, h1, -⟩ := hκ.track_bounds i
  exact ⟨pieceFrom _ _ hm (hl.trans_le h1).ne, parent_pieceFrom .., start_pieceFrom ..⟩

/-- Every piece starts with a track. -/
theorem exists_track (q : Fin (cutPieces D (straightCuts D κ 0)).card) :
    ∃ i, parent q = trackEdge i ∧ start q = trackFrom D κ i := by
  obtain ⟨hm, -, h1, -⟩ := hκ.isCuts_zero.piece_spec q
  simp only [straightCuts, Finset.mem_insert, Finset.mem_singleton] at hm
  by_cases hp : D.IsPlain (parent q)
  · obtain ⟨h₂, h₃⟩ := ends_zero_of_isPlain (κ := κ) hp
    refine ⟨.inl (parent q), rfl, ?_⟩
    rcases hm with hm | hm | hm | hm
    exacts [hm.trans h₂.symm, hm, absurd (hm.trans h₃) h1.ne, absurd hm h1.ne]
  · obtain ⟨c, hc⟩ : ∃ x : Fin D.numCrossings ⊕ Fin D.numCrossings,
        Sum.elim D.overEdge D.underEdge x = parent q := by
      simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hp
      obtain ⟨c, hc | hc⟩ := hp
      exacts [⟨.inl c, hc⟩, ⟨.inr c, hc⟩]
    rcases hm with hm | hm | hm | hm
    · exact ⟨.inr (c, false), hc.symm, hm⟩
    · exact ⟨.inl (parent q), rfl, hm⟩
    · refine ⟨.inr (c, true), hc.symm, hm.trans ?_⟩
      simp [trackFrom, CrossingEnd.edge, hc]
    · exact absurd hm h1.ne

/-- The ends of a track are the moved cuts. -/
theorem shrunkPoint_track (hA : CrossingsApart D) (i : Track D) :
    shrunkPoint D κ t (trackEdge i) (trackFrom D κ i) = trackFirst D κ t i ∧
      shrunkPoint D κ t (trackEdge i) (trackTo D κ i) = trackLast D κ t i := by
  have := hκ.pos
  have := hκ.lt_half
  rcases i with e | h
  · simp only [trackEdge, Sum.elim_inl, id_eq, trackFrom, trackTo, trackFirst, trackLast]
    by_cases he : D.IsPlain e
    · obtain ⟨h₁, h₂⟩ := ends_zero_of_isPlain (κ := κ) he
      rw [h₁, h₂]
      simp only [shrunkPoint, junction, if_true, one_ne_zero, if_false, he, true_and]
      by_cases hs : D.IsPlain (D.succEdge e)
      · simp [hs, lowEnd, highEnd, he, point_zero, point_one, D.tail_succEdge]
      · simp [hs]
    · obtain ⟨h₁, h₂⟩ := ends_zero_of_not_isPlain (κ := κ) he
      have a₁ : κ ≠ 0 := by linarith
      have a₂ : κ ≠ 1 := by linarith
      have a₃ : 1 - κ ≠ 0 := by linarith
      have a₄ : 1 - κ ≠ 1 := by linarith
      have a₅ : 1 - κ ≠ κ := by linarith
      rw [h₁, h₂]
      simp only [shrunkPoint, h₁, a₁, a₂, a₃, a₄, a₅, if_false, if_true, and_self]
  · obtain ⟨h₁, h₂⟩ := ends_zero_of_not_isPlain (κ := κ) h.not_isPlain_edge
    have hn := h.isPlain_next hA
    have hne := h.not_isPlain_edge
    have a₁ : κ ≠ 0 := by linarith
    have a₂ : κ ≠ 1 := by linarith
    have a₃ : 1 - κ ≠ 0 := by linarith
    have a₄ : 1 - κ ≠ 1 := by linarith
    have a₅ : 1 - κ ≠ κ := by linarith
    simp only [trackEdge, Sum.elim_inr, trackFrom, trackTo, trackFirst, trackLast,
      h.innerEnd_eq, h.outerEnd_eq hA]
    obtain ⟨x, _ | _⟩ := h
    · simp only [Bool.cond_false, h₁]
      simp only [shrunkPoint, junction, h₁, a₁, a₂, hne, if_false, if_true, CrossingEnd.next,
        Bool.cond_false, and_self]
    · simp only [Bool.cond_true, h₂]
      simp only [CrossingEnd.next, Bool.cond_true] at hn ⊢
      simp only [shrunkPoint, junction, h₁, a₃, a₄, a₅, hn, if_false, if_true, one_ne_zero,
        and_self]

/-- The moved cut after a piece is the moved stop. -/
theorem shrunkPoint_nextPiece (q : Fin (cutPieces D (straightCuts D κ 0)).card) :
    shrunkPoint D κ t (parent (hκ.isCuts_zero.nextPiece q))
      (start (hκ.isCuts_zero.nextPiece q)) = shrunkPoint D κ t (parent q) (stop q) := by
  obtain ⟨-, h0, -, -, hl, -, -⟩ := hκ.isCuts_zero.piece_spec q
  unfold IsCuts.nextPiece
  split_ifs with h
  · rw [parent_pieceFrom, start_pieceFrom, h]
    simp [shrunkPoint]
  · rw [parent_pieceFrom, start_pieceFrom]

variable (hA : CrossingsApart D) (ht : t ∈ Icc (0 : ℝ) 1)
include hA ht

/-- No straight part starts where one before an arm stops. -/
theorem low_ne_high {e f : Fin D.numEdges}
    (hf : ¬D.IsPlain f ∨ D.IsPlain f ∧ ¬D.IsPlain (D.succEdge f)) :
    point D e (lowEnd D κ t e) ≠ point D f (highEnd D κ t f) := by
  intro heq
  obtain ⟨q, hq, hs, -, -⟩ := hκ.exists_piece_straight ht e
  obtain ⟨r, hr, -, hl, -⟩ := hκ.exists_piece_straight ht f
  obtain rfl : q = (hκ.isCuts ht).nextPiece r := (hκ.isCuts ht).start_injective <| by
    rw [(hκ.isCuts ht).point_start_nextPiece, hq, hs, hr, hl]
    exact heq
  have := hκ.pos
  unfold IsCuts.nextPiece at hq hs
  split_ifs at hq hs with h1
  · rw [parent_pieceFrom, hr] at hq
    rw [start_pieceFrom] at hs
    rw [hl] at h1
    subst hq
    rcases hf with hf | ⟨hf, hf'⟩
    · have hp : D.IsPlain (D.succEdge f) := (hA f _ (D.tail_succEdge f)).resolve_left hf
      simp only [highEnd, lowEnd, hf, hp, if_false, if_true, Equiv.symm_apply_apply] at h1 hs
      nlinarith
    · simp only [highEnd, lowEnd, hf, hf', if_false, if_true] at h1 hs
      nlinarith
  · rw [parent_pieceFrom, hr] at hq
    rw [start_pieceFrom, hl] at hs
    subst hq
    exact (hκ.ends_mem ht f).2.1.ne' hs.symm.symm

omit hA in
/-- Straight parts stop in different points. -/
theorem high_injective {e f : Fin D.numEdges}
    (h : point D e (highEnd D κ t e) = point D f (highEnd D κ t f)) : e = f := by
  obtain ⟨q, hq, -, hl, -⟩ := hκ.exists_piece_straight ht e
  obtain ⟨r, hr, -, hl', -⟩ := hκ.exists_piece_straight ht f
  rw [← hq, ← hr]
  exact congrArg parent ((hκ.isCuts ht).stop_injective (by rw [hq, hr, hl, hl']; exact h))

omit hA in
/-- Straight parts start in different points. -/
theorem low_injective {e f : Fin D.numEdges}
    (h : point D e (lowEnd D κ t e) = point D f (lowEnd D κ t f)) : e = f := by
  obtain ⟨q, hq, hs, -, -⟩ := hκ.exists_piece_straight ht e
  obtain ⟨r, hr, hs', -, -⟩ := hκ.exists_piece_straight ht f
  rw [← hq, ← hr]
  exact congrArg parent ((hκ.isCuts ht).start_injective (by rw [hq, hr, hs, hs']; exact h))

/-- Tracks begin in different points. -/
theorem trackFirst_injective : Function.Injective (trackFirst D κ t) := by
  have key : ∀ h : CrossingEnd D, ∃ f, trackFirst D κ t (.inr h) = point D f (highEnd D κ t f) ∧
      (¬D.IsPlain f ∨ D.IsPlain f ∧ ¬D.IsPlain (D.succEdge f)) ∧
      f = bif h.2 then h.edge else h.next := by
    rintro ⟨x, _ | _⟩
    · refine ⟨_, CrossingEnd.outerEnd_eq (x, false) hA, .inr ⟨CrossingEnd.isPlain_next _ hA, ?_⟩,
        rfl⟩
      simpa [CrossingEnd.next] using CrossingEnd.not_isPlain_edge (D := D) (x, false)
    · exact ⟨_, CrossingEnd.innerEnd_eq (x, true), .inl (CrossingEnd.not_isPlain_edge _), rfl⟩
  rintro (e | h) (e' | h') heq
  · exact congrArg _ (hκ.low_injective ht heq)
  · obtain ⟨f, hf, hP, -⟩ := key h'
    exact absurd (heq.trans hf) (hκ.low_ne_high hA ht hP)
  · obtain ⟨f, hf, hP, -⟩ := key h
    exact absurd (heq.symm.trans hf) (hκ.low_ne_high hA ht hP)
  · obtain ⟨f, hf, -, hb⟩ := key h
    obtain ⟨f', hf', -, hb'⟩ := key h'
    have he := hb.symm.trans ((hκ.high_injective ht (hf.symm.trans (heq.trans hf'))).trans hb')
    obtain ⟨x, b⟩ := h
    obtain ⟨x', b'⟩ := h'
    cases b <;> cases b' <;> simp only [Bool.cond_true, Bool.cond_false] at he
    · exact congrArg _ (CrossingEnd.eq_of_edge_eq _ (D.succEdge.symm.injective he) rfl)
    · exact absurd (he ▸ CrossingEnd.isPlain_next (x, false) hA)
        (CrossingEnd.not_isPlain_edge _)
    · exact absurd (he.symm ▸ CrossingEnd.isPlain_next (x', false) hA)
        (CrossingEnd.not_isPlain_edge _)
    · exact congrArg _ (CrossingEnd.eq_of_edge_eq _ he rfl)

omit ht in
/-- The moved piece of a track is the track. -/
theorem moved_track {q : Fin (cutPieces D (straightCuts D κ 0)).card} {i : Track D}
    (hp : parent q = trackEdge i) (hs : start q = trackFrom D κ i) :
    shrunkPoint D κ t (parent q) (start q) = trackFirst D κ t i ∧
      shrunkPoint D κ t (parent ((cutDiagram D _ hκ.isCuts_zero).succEdge q))
        (start ((cutDiagram D _ hκ.isCuts_zero).succEdge q)) = trackLast D κ t i := by
  have h := hκ.shrunkPoint_track (t := t) hA i
  have hn : (cutDiagram D _ hκ.isCuts_zero).succEdge q = hκ.isCuts_zero.nextPiece q :=
    (cutDiagram D _ hκ.isCuts_zero).follows_iff.1 (hκ.isCuts_zero.point_start_nextPiece q)
  refine ⟨by rw [hp, hs]; exact h.1, ?_⟩
  rw [hn]
  rw [hκ.shrunkPoint_nextPiece, hκ.stop_eq hp hs, hp]
  exact h.2

omit hA ht in
/-- The piece around a crossing begins with the straight part. -/
theorem crossing_piece (c : Fin D.numCrossings) :
    start (hκ.isCuts_zero.overPiece c) = trackFrom D κ (.inl (D.overEdge c)) ∧
      start (hκ.isCuts_zero.underPiece c) = trackFrom D κ (.inl (D.underEdge c)) := by
  obtain ⟨q, -, hs, -, ho, -⟩ :=
    hκ.exists_piece_straight (left_mem_Icc.2 zero_le_one) (D.overEdge c)
  obtain ⟨r, -, hs', -, -, hu⟩ :=
    hκ.exists_piece_straight (left_mem_Icc.2 zero_le_one) (D.underEdge c)
  exact ⟨(congrArg start (ho c rfl)).symm.trans hs, (congrArg start (hu c rfl)).symm.trans hs'⟩

/-- **Positions.**  While the crossings shrink, the moved starts of the pieces are in position. -/
theorem isPosition : IsPosition (cutDiagram D _ hκ.isCuts_zero)
    fun q => shrunkPoint D κ t (parent q) (start q) := by
  have hS := hκ.isCuts_zero
  set E := cutDiagram D _ hκ.isCuts_zero with hE
  choose τ hτp hτs using hκ.exists_track
  have hfirst : ∀ q, shrunkPoint D κ t (parent q) (start q) = trackFirst D κ t (τ q) := fun q =>
    (hκ.moved_track hA (hτp q) (hτs q)).1
  have hlast : ∀ q, shrunkPoint D κ t (parent (E.succEdge q)) (start (E.succEdge q)) =
      trackLast D κ t (τ q) := fun q => (hκ.moved_track hA (hτp q) (hτs q)).2
  have hτ : Function.Injective τ := fun q q' h =>
    piece_ext ((hτp q).trans ((congrArg trackEdge h).trans (hτp q').symm))
      ((hτs q).trans ((congrArg (trackFrom D κ) h).trans (hτs q').symm))
  have ho : ∀ c, τ (hκ.isCuts_zero.overPiece c) = .inl (D.overEdge c) := fun c =>
    hκ.trackFirst_injective hA ht <| (hfirst _).symm.trans
      (hκ.moved_track hA (hκ.isCuts_zero.parent_overPiece c) (hκ.crossing_piece c).1).1
  have hu : ∀ c, τ (hκ.isCuts_zero.underPiece c) = .inl (D.underEdge c) := fun c =>
    hκ.trackFirst_injective hA ht <| (hfirst _).symm.trans
      (hκ.moved_track hA (hκ.isCuts_zero.parent_underPiece c) (hκ.crossing_piece c).2).1
  suffices key : ∀ (T : Fin E.numEdges → ℝ × ℝ) (σ : Fin E.numEdges → Track D),
      (∀ q, T q = trackFirst D κ t (σ q)) → (∀ q, T (E.succEdge q) = trackLast D κ t (σ q)) →
      Function.Injective σ → (∀ c, σ (E.overEdge c) = .inl (D.overEdge c)) →
      (∀ c, σ (E.underEdge c) = .inl (D.underEdge c)) → IsPosition E T from
    key _ τ hfirst hlast hτ ho hu
  intro T σ h₁ h₂ hσ ho hu
  have hseg : ∀ q, movedSegment E T q =
      segment ℝ (trackFirst D κ t (σ q)) (trackLast D κ t (σ q)) := fun q =>
    congrArg₂ (segment ℝ) (h₁ q) (h₂ q)
  have hcorners : ∀ c, movedCorners E T c = shrunkCorners D κ t c := fun c => by
    rw [movedCorners, h₂, h₂, h₁, h₁, ho, hu]
    rfl
  refine ⟨fun q q' h => hσ (hκ.trackFirst_injective hA ht ((h₁ q).symm.trans (h.trans (h₁ q')))),
    fun c => ?_, fun q q' hne hc => ?_, fun c q hq hq' => ?_, fun c c' hne => ?_⟩
  · obtain ⟨q, hq, hs, hl, hqo, -⟩ := hκ.exists_piece_straight ht (D.overEdge c)
    obtain ⟨r, hr, hs', hl', -, hru⟩ := hκ.exists_piece_straight ht (D.underEdge c)
    have h := (cutDiagram D _ (hκ.isCuts ht)).crosses c
    simp only [cutDiagram, ← hqo c rfl, ← hru c rfl, hq, hr, hs, hl, hs', hl'] at h
    rw [h₂, h₂, h₁, h₁, ho, hu]
    exact h
  · rw [hseg, hseg, h₂, h₂, h₁, h₁]
    exact hκ.track_meet ht hA (hσ.ne hne) fun c =>
      ⟨fun h => (hc c).1 ⟨hσ ((ho c).trans h.1), hσ ((hu c).trans h.2)⟩,
        fun h => (hc c).2 ⟨hσ ((ho c).trans h.1), hσ ((hu c).trans h.2)⟩⟩
  · rw [hseg, h₂, h₁, hcorners]
    exact hκ.quad_track ht (fun h => hq (hσ (h.trans (ho c).symm)))
      fun h => hq' (hσ (h.trans (hu c).symm))
  · rw [hcorners, hcorners]
    exact hκ.quad_quad ht hne

end IsThin

end FloerLinks.SameLink
