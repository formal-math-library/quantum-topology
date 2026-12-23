/-
The segments between the moving corners while crossings shrink.
-/
import Canon.Lemmas.FloerLinks.SameLink.Cut
import Canon.Lemmas.FloerLinks.SameLink.ShrinkCorner

/-!
# Tracks of shrinking crossings

While the crossings shrink, every segment keeps a straight part, and at each corner of a crossing
a short arm joins the straight parts of the two segments there.  At a thin size these tracks, and
the quadrilaterals they form at the crossings, meet as those of a drawn diagram do.

## Main definitions

* `FloerLinks.SameLink.lowEnd`, `FloerLinks.SameLink.highEnd`: the straight parts.
* `FloerLinks.SameLink.trackFirst`, `FloerLinks.SameLink.trackLast`: the ends of tracks.

## Main results

* `FloerLinks.SameLink.IsThin.track_meet`: tracks meet at most in common ends.
* `FloerLinks.SameLink.IsThin.quad_track`: so do quadrilaterals and tracks.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {κ t : ℝ}

open Classical in
/-- Where the straight part of a segment begins at the time `t`. -/
def lowEnd (D : DrawnDiagram) (κ t : ℝ) (e : Fin D.numEdges) : ℝ :=
  if D.IsPlain e then if D.IsPlain (D.succEdge.symm e) then 0 else t * κ else (1 - t) * κ

open Classical in
/-- Where the straight part of a segment stops at the time `t`. -/
def highEnd (D : DrawnDiagram) (κ t : ℝ) (e : Fin D.numEdges) : ℝ :=
  if D.IsPlain e then if D.IsPlain (D.succEdge e) then 1 else 1 - t * κ else 1 - (1 - t) * κ

/-- The parameters cutting off the straight parts. -/
def straightCuts (D : DrawnDiagram) (κ t : ℝ) (e : Fin D.numEdges) : Finset ℝ :=
  {0, lowEnd D κ t e, highEnd D κ t e, 1}

/-- The end of an arm in the segment of the crossing. -/
def innerEnd (κ t : ℝ) (h : CrossingEnd D) : ℝ × ℝ := h.corner - ((1 - t) * κ) • h.inward

/-- The end of an arm in the other segment. -/
def outerEnd (κ t : ℝ) (h : CrossingEnd D) : ℝ × ℝ := h.corner + (t * κ) • h.outward

/-- The tracks: straight parts and arms. -/
abbrev Track (D : DrawnDiagram) : Type := Fin D.numEdges ⊕ CrossingEnd D

/-- Where a track begins. -/
def trackFirst (D : DrawnDiagram) (κ t : ℝ) : Track D → ℝ × ℝ
  | .inl e => point D e (lowEnd D κ t e)
  | .inr h => bif h.2 then innerEnd κ t h else outerEnd κ t h

/-- Where a track stops. -/
def trackLast (D : DrawnDiagram) (κ t : ℝ) : Track D → ℝ × ℝ
  | .inl e => point D e (highEnd D κ t e)
  | .inr h => bif h.2 then outerEnd κ t h else innerEnd κ t h

/-- The corners of the quadrilateral of a crossing at the time `t`. -/
def shrunkCorners (D : DrawnDiagram) (κ t : ℝ) (c : Fin D.numCrossings) : Set (ℝ × ℝ) :=
  {trackFirst D κ t (.inl (D.overEdge c)), trackLast D κ t (.inl (D.overEdge c)),
    trackFirst D κ t (.inl (D.underEdge c)), trackLast D κ t (.inl (D.underEdge c))}

namespace CrossingEnd

variable (h : CrossingEnd D)

/-- The inner end of an arm is an end of the straight part. -/
theorem innerEnd_eq : innerEnd κ t h =
    point D h.edge (bif h.2 then highEnd D κ t h.edge else lowEnd D κ t h.edge) := by
  rw [innerEnd, ← h.point_edge]
  have hp := h.not_isPlain_edge
  obtain ⟨x, _ | _⟩ := h <;> simp [lowEnd, highEnd, hp]

/-- The other segment starts or stops at the arm. -/
theorem end_next (hA : CrossingsApart D) :
    bif h.2 then lowEnd D κ t h.next = t * κ else highEnd D κ t h.next = 1 - t * κ := by
  have hn := h.isPlain_next hA
  have hp := h.not_isPlain_edge
  obtain ⟨x, _ | _⟩ := h
  · have he : ¬D.IsPlain (D.succEdge (next (x, false))) := by
      simpa [next] using hp
    simp [highEnd, hn, he]
  · have he : ¬D.IsPlain (D.succEdge.symm (next (x, true))) := by
      simpa [next] using hp
    simp [lowEnd, hn, he]

/-- The outer end of an arm is an end of the straight part. -/
theorem outerEnd_eq (hA : CrossingsApart D) : outerEnd κ t h =
    point D h.next (bif h.2 then lowEnd D κ t h.next else highEnd D κ t h.next) := by
  rw [outerEnd, ← h.point_next]
  have he := h.end_next (κ := κ) (t := t) hA
  obtain ⟨x, _ | _⟩ := h <;> simp only [Bool.cond_true, Bool.cond_false] at he ⊢ <;> rw [he]

/-- An arm runs between its two ends. -/
theorem trackSegment_eq : segment ℝ (trackFirst D κ t (.inr h)) (trackLast D κ t (.inr h)) =
    segment ℝ (innerEnd κ t h) (outerEnd κ t h) := by
  obtain ⟨x, _ | _⟩ := h
  exacts [segment_symm ℝ _ _, rfl]

/-- The ends of an arm. -/
theorem trackEnds_eq :
    ({trackFirst D κ t (.inr h), trackLast D κ t (.inr h)} : Set (ℝ × ℝ)) =
      {innerEnd κ t h, outerEnd κ t h} := by
  obtain ⟨x, _ | _⟩ := h
  exacts [pair_comm _ _, rfl]

/-- An arm lies in its parallelogram. -/
theorem arm_subset_box (hκ : 0 ≤ κ) (ht : t ∈ Icc (0 : ℝ) 1) :
    segment ℝ (innerEnd κ t h) (outerEnd κ t h) ⊆ h.box κ := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨(a * ((1 - t) * κ), b * (t * κ)), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · have := sub_nonneg.2 ht.2
    positivity
  · have h1 : a * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    linear_combination κ * h1
  · have := ht.1
    positivity
  · have h1 : b * t ≤ 1 := by nlinarith [ht.1, ht.2]
    linear_combination κ * h1
  · simp only [innerEnd, outerEnd]
    obtain rfl : b = 1 - a := by linarith
    module

end CrossingEnd

namespace IsThin

variable (hκ : IsThin D κ) (ht : t ∈ Icc (0 : ℝ) 1)
include hκ ht

/-- The straight part lies on its segment, and is not empty. -/
theorem ends_mem (e : Fin D.numEdges) : 0 ≤ lowEnd D κ t e ∧
    lowEnd D κ t e < highEnd D κ t e ∧ highEnd D κ t e ≤ 1 := by
  have h0 : 0 ≤ t * κ ∧ t * κ ≤ κ ∧ 0 ≤ (1 - t) * κ ∧ (1 - t) * κ ≤ κ :=
    ⟨mul_nonneg ht.1 hκ.pos.le, mul_le_of_le_one_left hκ.pos.le ht.2,
      mul_nonneg (sub_nonneg.2 ht.2) hκ.pos.le,
      mul_le_of_le_one_left hκ.pos.le (by linarith [ht.1])⟩
  have := hκ.lt_half
  have := hκ.pos
  unfold lowEnd highEnd
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The crossings lie inside the straight parts. -/
theorem param_mem_straight (h : CrossingEnd D) :
    h.param ∈ Ioo (lowEnd D κ t h.edge) (highEnd D κ t h.edge) := by
  have h0 : (1 - t) * κ ≤ κ := mul_le_of_le_one_left hκ.pos.le (by linarith [ht.1])
  obtain ⟨h₁, h₂⟩ := hκ.param h
  simp only [lowEnd, highEnd, h.not_isPlain_edge, if_false]
  constructor <;> linarith

/-- They are cuts. -/
theorem isCuts : IsCuts D (straightCuts D κ t) where
  zero_mem e := by simp [straightCuts]
  one_mem e := by simp [straightCuts]
  subset e x hx := by
    obtain ⟨h₁, h₂, h₃⟩ := hκ.ends_mem ht e
    simp only [straightCuts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  over_notMem c hm := by
    obtain ⟨h₁, h₂⟩ := hκ.param_mem_straight ht (.inl c, true)
    have := overParam_mem (D := D) c
    simp only [straightCuts, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [CrossingEnd.param, CrossingEnd.edge, Sum.elim_inl] at h₁ h₂
    rcases hm with hm | hm | hm | hm <;> linarith [this.1, this.2]
  under_notMem c hm := by
    obtain ⟨h₁, h₂⟩ := hκ.param_mem_straight ht (.inr c, true)
    have := underParam_mem (D := D) c
    simp only [straightCuts, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [CrossingEnd.param, CrossingEnd.edge, Sum.elim_inr] at h₁ h₂
    rcases hm with hm | hm | hm | hm <;> linarith [this.1, this.2]

/-- Each straight part is a piece, around the crossing if there is one. -/
theorem exists_piece_straight (e : Fin D.numEdges) :
    ∃ q : Fin (cutPieces D (straightCuts D κ t)).card, parent q = e ∧
      start q = lowEnd D κ t e ∧ stop q = highEnd D κ t e ∧
      (∀ c, e = D.overEdge c → q = (hκ.isCuts ht).overPiece c) ∧
      ∀ c, e = D.underEdge c → q = (hκ.isCuts ht).underPiece c := by
  obtain ⟨h₁, h₂, h₃⟩ := hκ.ends_mem ht e
  have hm : lowEnd D κ t e ∈ straightCuts D κ t e :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  set q := pieceFrom e (lowEnd D κ t e) hm (h₂.trans_le h₃).ne with hq
  have hp : parent q = e := parent_pieceFrom ..
  have hs : start q = lowEnd D κ t e := start_pieceFrom ..
  have hl : stop q = highEnd D κ t e := by
    rw [stop, hp, hs]
    refine nextCut_eq ((hκ.isCuts ht).one_mem e) (by simp [straightCuts]) h₂
      (h₂.trans_le h₃) fun z hz => ?_
    simp only [straightCuts, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [.inl h₁, .inl le_rfl, .inr le_rfl, .inr h₃]
  refine ⟨q, hp, hs, hl, fun c hc => (hκ.isCuts ht).eq_overPiece (hp.trans hc) ?_,
    fun c hc => (hκ.isCuts ht).eq_underPiece (hp.trans hc) ?_⟩
  · rw [hs, hl, hc]
    exact Ioo_subset_Icc_self (hκ.param_mem_straight ht (.inl c, true))
  · rw [hs, hl, hc]
    exact Ioo_subset_Icc_self (hκ.param_mem_straight ht (.inr c, true))

/-- The corners of a shrunk crossing are those of its pieces. -/
theorem shrunkCorners_eq (c : Fin D.numCrossings) :
    shrunkCorners D κ t c = pieceCorners (hκ.isCuts ht) c := by
  obtain ⟨q, -, hs, hl, ho, -⟩ := hκ.exists_piece_straight ht (D.overEdge c)
  obtain ⟨r, -, hs', hl', -, hu⟩ := hκ.exists_piece_straight ht (D.underEdge c)
  simp only [shrunkCorners, pieceCorners, trackFirst, trackLast, ← ho c rfl, ← hu c rfl, hs, hl,
    hs', hl']

/-- A shrunk quadrilateral lies in that of the crossing. -/
theorem hull_shrunk_subset (c : Fin D.numCrossings) :
    convexHull ℝ (shrunkCorners D κ t c) ⊆ convexHull ℝ (corners D c) := by
  rw [hκ.shrunkCorners_eq ht]
  exact (hκ.isCuts ht).hull_subset c

/-- A straight part lies on its segment. -/
theorem straight_subset (e : Fin D.numEdges) :
    segment ℝ (trackFirst D κ t (.inl e)) (trackLast D κ t (.inl e)) ⊆
      segment ℝ (D.tail e) (D.head e) := by
  obtain ⟨h₁, h₂, h₃⟩ := hκ.ends_mem ht e
  exact (convex_segment _ _).segment_subset
    (mem_segment_iff.2 ⟨_, ⟨h₁, (h₂.trans_le h₃).le⟩, rfl⟩)
    (mem_segment_iff.2 ⟨_, ⟨h₁.trans h₂.le, h₃⟩, rfl⟩)

/-- Straight parts not forming a crossing meet at most in common ends. -/
theorem straight_straight {e f : Fin D.numEdges} (hne : e ≠ f)
    (hc : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = f) ∧
      ¬(D.overEdge c = f ∧ D.underEdge c = e)) :
    segment ℝ (trackFirst D κ t (.inl e)) (trackLast D κ t (.inl e)) ∩
        segment ℝ (trackFirst D κ t (.inl f)) (trackLast D κ t (.inl f)) ⊆
      ({trackFirst D κ t (.inl e), trackLast D κ t (.inl e)} : Set (ℝ × ℝ)) ∩
        {trackFirst D κ t (.inl f), trackLast D κ t (.inl f)} := by
  obtain ⟨q, hq, hs, hl, -⟩ := hκ.exists_piece_straight ht e
  obtain ⟨r, hr, hs', hl', -⟩ := hκ.exists_piece_straight ht f
  have h := (cutDiagram D _ (hκ.isCuts ht)).meet q r
    (fun h => hne (hq.symm.trans ((congrArg parent h).trans hr))) fun c =>
    ⟨fun h => (hc c).1 ⟨((hκ.isCuts ht).parent_overPiece c).symm.trans
        ((congrArg parent h.1).trans hq),
      ((hκ.isCuts ht).parent_underPiece c).symm.trans ((congrArg parent h.2).trans hr)⟩,
    fun h => (hc c).2 ⟨((hκ.isCuts ht).parent_overPiece c).symm.trans
        ((congrArg parent h.1).trans hr),
      ((hκ.isCuts ht).parent_underPiece c).symm.trans ((congrArg parent h.2).trans hq)⟩⟩
  simp only [cutDiagram, hq, hr, hs, hl, hs', hl'] at h
  exact h

/-- A shrunk quadrilateral meets other straight parts at most in common ends. -/
theorem quad_straight {c : Fin D.numCrossings} {e : Fin D.numEdges} (ho : e ≠ D.overEdge c)
    (hu : e ≠ D.underEdge c) :
    convexHull ℝ (shrunkCorners D κ t c) ∩
        segment ℝ (trackFirst D κ t (.inl e)) (trackLast D κ t (.inl e)) ⊆
      shrunkCorners D κ t c ∩ {trackFirst D κ t (.inl e), trackLast D κ t (.inl e)} := by
  obtain ⟨q, hq, hs, hl, -⟩ := hκ.exists_piece_straight ht e
  rw [hκ.shrunkCorners_eq ht]
  rintro z ⟨hz, hz'⟩
  simp only [trackFirst, trackLast, segment_point (hκ.ends_mem ht e).2.1.le] at hz'
  obtain ⟨a, ha, rfl⟩ := hz'
  rw [← hs, ← hl] at ha
  rw [← hq] at hz ⊢
  obtain ⟨h₁, h₂⟩ := (hκ.isCuts ht).hull_inter_piece
    (fun h => ho (hq.symm.trans ((congrArg parent h).trans ((hκ.isCuts ht).parent_overPiece c))))
    (fun h => hu (hq.symm.trans ((congrArg parent h).trans ((hκ.isCuts ht).parent_underPiece c))))
    ha hz
  refine ⟨h₁, ?_⟩
  simp only [trackFirst, trackLast, hq, ← hs, ← hl, mem_insert_iff, mem_singleton_iff]
  rcases h₂ with rfl | rfl <;> simp

/-- Shrunk quadrilaterals meet at most in common corners. -/
theorem quad_quad {c c' : Fin D.numCrossings} (hne : c ≠ c') :
    convexHull ℝ (shrunkCorners D κ t c) ∩ convexHull ℝ (shrunkCorners D κ t c') ⊆
      shrunkCorners D κ t c ∩ shrunkCorners D κ t c' := by
  rintro z ⟨hz, hz'⟩
  rw [hκ.shrunkCorners_eq ht] at hz hz'
  obtain ⟨h, h'⟩ := D.quad_quad c c' hne
    ⟨(hκ.isCuts ht).hull_subset c hz, (hκ.isCuts ht).hull_subset c' hz'⟩
  rw [hκ.shrunkCorners_eq ht, hκ.shrunkCorners_eq ht]
  exact ⟨(hκ.isCuts ht).mem_pieceCorners_of_mem_corners hz h,
    (hκ.isCuts ht).mem_pieceCorners_of_mem_corners hz' h'⟩

omit hκ ht in
/-- The corners of a shrunk crossing are inner ends of its arms. -/
theorem exists_innerEnd {c : Fin D.numCrossings} {z : ℝ × ℝ}
    (hz : z ∈ shrunkCorners D κ t c) : ∃ h : CrossingEnd D, h.crossing = c ∧
      z = innerEnd κ t h := by
  rcases hz with rfl | rfl | rfl | rfl
  exacts [⟨(.inl c, false), rfl, (CrossingEnd.innerEnd_eq (.inl c, false)).symm⟩,
    ⟨(.inl c, true), rfl, (CrossingEnd.innerEnd_eq (.inl c, true)).symm⟩,
    ⟨(.inr c, false), rfl, (CrossingEnd.innerEnd_eq (.inr c, false)).symm⟩,
    ⟨(.inr c, true), rfl, (CrossingEnd.innerEnd_eq (.inr c, true)).symm⟩]

omit hκ ht in
/-- The inner end of an arm is a corner of its shrunk crossing. -/
theorem innerEnd_mem (h : CrossingEnd D) :
    innerEnd κ t h ∈ shrunkCorners D κ t h.crossing := by
  rw [h.innerEnd_eq]
  obtain ⟨c | c, _ | _⟩ := h <;>
    simp [CrossingEnd.edge, CrossingEnd.crossing, shrunkCorners, trackFirst, trackLast]

/-- An arm meets the quadrilateral of its crossing in its inner end only. -/
theorem quad_arm (h : CrossingEnd D) :
    convexHull ℝ (shrunkCorners D κ t h.crossing) ∩
      segment ℝ (innerEnd κ t h) (outerEnd κ t h) ⊆ {innerEnd κ t h} := by
  obtain ⟨ℓ, hu, hw, hℓ⟩ := hκ.separates h
  set B := innerEnd κ t h with hB
  set C : Set (ℝ × ℝ) := {z | z = B ∨ ℓ z < ℓ B} with hC
  have hconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simpa using hx
    obtain rfl : b = 1 - a := by linarith
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact Or.inl (by module)
      · exact Or.inr (by simp only [map_add, map_smul, smul_eq_mul]; nlinarith)
    · rcases hy with rfl | hy
      · exact Or.inr (by simp only [map_add, map_smul, smul_eq_mul]; nlinarith)
      · exact Or.inr (by simp only [map_add, map_smul, smul_eq_mul]; nlinarith)
  rintro z ⟨hz, a, b, ha, hb, hab, rfl⟩
  have hsub : shrunkCorners D κ t h.crossing ⊆ C := by
    intro z hz
    obtain ⟨h', hc, rfl⟩ := exists_innerEnd hz
    rcases eq_or_ne h' h with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (hℓ h' hc hne _ ⟨mul_nonneg (sub_nonneg.2 ht.2) hκ.pos.le,
        mul_le_of_le_one_left hκ.pos.le (by linarith [ht.1])⟩)
  rcases convexHull_min hsub hconv hz with h₁ | h₁
  · exact h₁
  · obtain rfl : a = 1 - b := by linarith
    simp only [hB, innerEnd, outerEnd, map_add, map_smul, map_sub, smul_eq_mul] at h₁
    have : 0 ≤ b * κ * (t * ℓ h.outward + (1 - t) * ℓ h.inward) :=
      mul_nonneg (mul_nonneg hb hκ.pos.le)
        (add_nonneg (mul_nonneg ht.1 hw.le) (mul_nonneg (sub_nonneg.2 ht.2) hu.le))
    linarith

/-- An arm meets the straight part after it in its outer end only. -/
theorem arm_straight_next (hA : CrossingsApart D) (h : CrossingEnd D) :
    segment ℝ (innerEnd κ t h) (outerEnd κ t h) ∩
      segment ℝ (trackFirst D κ t (.inl h.next)) (trackLast D κ t (.inl h.next)) ⊆
        {outerEnd κ t h} := by
  obtain ⟨ℓ, hu, hw, -⟩ := hκ.separates h
  rintro z ⟨⟨a, b, ha, hb, hab, rfl⟩, hz⟩
  simp only [trackFirst, trackLast, segment_point (hκ.ends_mem ht h.next).2.1.le] at hz
  obtain ⟨r, hr, hz⟩ := hz
  obtain ⟨μ, hμ, hzμ⟩ : ∃ μ, t * κ ≤ μ ∧ point D h.next r = h.corner + μ • h.outward := by
    have he := h.end_next (κ := κ) (t := t) hA
    rcases hb' : h.2 <;> simp only [hb', Bool.cond_true, Bool.cond_false] at he
    · exact ⟨1 - r, by linarith [hr.2], by rw [← h.point_next]; simp [hb']⟩
    · exact ⟨r, by linarith [hr.1], by rw [← h.point_next]; simp [hb']⟩
  rw [hz.symm.trans hzμ, mem_singleton_iff, outerEnd]
  have e := congrArg ℓ (hz.symm.trans hzμ)
  simp only [innerEnd, outerEnd, map_add, map_smul, map_sub, smul_eq_mul] at e
  obtain rfl : a = 1 - b := by linarith
  have e' : (μ - b * (t * κ)) * ℓ h.outward + (1 - b) * ((1 - t) * κ) * ℓ h.inward = 0 := by
    linear_combination -e
  have h₁ : (μ - t * κ) + (1 - b) * (t * κ) ≤ 0 := by
    by_contra! hlt
    have h₂ : 0 ≤ (1 - b) * ((1 - t) * κ) * ℓ h.inward :=
      mul_nonneg (mul_nonneg ha (mul_nonneg (sub_nonneg.2 ht.2) hκ.pos.le)) hu.le
    have h₃ := mul_pos hlt hw
    linarith
  have h₄ := mul_nonneg ha (mul_nonneg ht.1 hκ.pos.le)
  rw [show μ = t * κ by linarith]

omit hκ ht in
/-- The straight part of a segment of a crossing lies in its quadrilateral. -/
theorem straight_edge_subset (h : CrossingEnd D) :
    segment ℝ (trackFirst D κ t (.inl h.edge)) (trackLast D κ t (.inl h.edge)) ⊆
      convexHull ℝ (shrunkCorners D κ t h.crossing) := by
  refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ?_)
    (subset_convexHull ℝ _ ?_) <;>
  obtain ⟨c | c, b⟩ := h <;> simp [CrossingEnd.edge, CrossingEnd.crossing, shrunkCorners]

/-- An arm meets a straight part at most in a common end. -/
theorem arm_straight (hA : CrossingsApart D) (h : CrossingEnd D) (f : Fin D.numEdges) :
    segment ℝ (innerEnd κ t h) (outerEnd κ t h) ∩
        segment ℝ (trackFirst D κ t (.inl f)) (trackLast D κ t (.inl f)) ⊆
      ({innerEnd κ t h, outerEnd κ t h} : Set (ℝ × ℝ)) ∩
        {trackFirst D κ t (.inl f), trackLast D κ t (.inl f)} := by
  rintro z ⟨hz, hz'⟩
  rcases eq_or_ne f h.edge with rfl | he
  · obtain rfl := hκ.quad_arm ht h ⟨straight_edge_subset h hz', hz⟩
    refine ⟨Or.inl rfl, ?_⟩
    rw [h.innerEnd_eq]
    cases h.2 <;> simp [trackFirst, trackLast]
  rcases eq_or_ne f h.next with rfl | hn
  · obtain rfl := hκ.arm_straight_next ht hA h ⟨hz, hz'⟩
    refine ⟨Or.inr rfl, ?_⟩
    rw [h.outerEnd_eq hA]
    cases h.2 <;> simp [trackFirst, trackLast]
  exact absurd (hκ.straight_subset ht f hz')
    (disjoint_left.1 (hκ.edge_disjoint h f he hn) (h.arm_subset_box hκ.pos.le ht hz))

/-- Tracks that form no crossing meet at most in common ends. -/
theorem track_meet (hA : CrossingsApart D) {i j : Track D} (hne : i ≠ j)
    (hc : ∀ c, ¬(.inl (D.overEdge c) = i ∧ .inl (D.underEdge c) = j) ∧
      ¬(.inl (D.overEdge c) = j ∧ .inl (D.underEdge c) = i)) :
    segment ℝ (trackFirst D κ t i) (trackLast D κ t i) ∩
        segment ℝ (trackFirst D κ t j) (trackLast D κ t j) ⊆
      ({trackFirst D κ t i, trackLast D κ t i} : Set (ℝ × ℝ)) ∩
        {trackFirst D κ t j, trackLast D κ t j} := by
  rcases i with e | h <;> rcases j with f | h' <;>
    try simp only [CrossingEnd.trackSegment_eq, CrossingEnd.trackEnds_eq]
  · exact hκ.straight_straight ht (fun h => hne (congrArg Sum.inl h)) fun c =>
      ⟨fun h => (hc c).1 ⟨congrArg _ h.1, congrArg _ h.2⟩,
        fun h => (hc c).2 ⟨congrArg _ h.1, congrArg _ h.2⟩⟩
  · exact fun z hz => (hκ.arm_straight ht hA h' e ⟨hz.2, hz.1⟩).symm
  · exact hκ.arm_straight ht hA h f
  · rintro z ⟨hz, hz'⟩
    exact (disjoint_left.1 (hκ.box_disjoint h h' fun e => hne (congrArg Sum.inr e))
      (h.arm_subset_box hκ.pos.le ht hz) (h'.arm_subset_box hκ.pos.le ht hz')).elim

/-- A shrunk quadrilateral meets the other tracks at most in common ends. -/
theorem quad_track {c : Fin D.numCrossings} {i : Track D} (ho : i ≠ .inl (D.overEdge c))
    (hu : i ≠ .inl (D.underEdge c)) :
    convexHull ℝ (shrunkCorners D κ t c) ∩
        segment ℝ (trackFirst D κ t i) (trackLast D κ t i) ⊆
      shrunkCorners D κ t c ∩ {trackFirst D κ t i, trackLast D κ t i} := by
  rcases i with e | h
  · exact hκ.quad_straight ht (fun h => ho (congrArg _ h)) fun h => hu (congrArg _ h)
  rw [h.trackSegment_eq, h.trackEnds_eq]
  rintro z ⟨hz, hz'⟩
  rcases eq_or_ne c h.crossing with rfl | hc
  · obtain rfl := hκ.quad_arm ht h ⟨hz, hz'⟩
    exact ⟨innerEnd_mem h, Or.inl rfl⟩
  · exact absurd (hκ.hull_shrunk_subset ht c hz)
      (disjoint_left.1 (hκ.quad_disjoint h c hc) (h.arm_subset_box hκ.pos.le ht hz'))

end IsThin

end FloerLinks.SameLink
