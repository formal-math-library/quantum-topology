/-
The turning of a resolution at the ends of the segments of a drawn diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.EndPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.TurnAngle
import Canon.LinkPoly.MOYEvaluation

/-!
# The turning at the ends of segments

The quadrilaterals of two segments that follow each other meet only at ends of segments.  So a
resolution turns at their common end as the diagram does, up to the angles between the segments and
the ends of the ladders.

## Main definitions

* `GlFoam.DrawnDiagram.quad`: the quadrilateral of the crossing of a segment.
* `GlFoam.DrawnDiagram.pieceDir`: the direction of a piece of a resolution.

## Main results

* `GlFoam.DrawnDiagram.turnAngle_endPiece`
-/

namespace GlFoam.DrawnDiagram

open Set

variable (D : DrawnDiagram)

/-- The quadrilateral of a crossing. -/
def hull (c : Fin D.numCrossings) : Set (ℝ × ℝ) :=
  convexHull ℝ {D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
    D.head (D.underEdge c)}

open Classical in
/-- The quadrilateral of the crossing of a segment, or the segment itself if it is in no
crossing. -/
noncomputable def quad (e : Fin D.numEdges) : Set (ℝ × ℝ) :=
  if h : ∃ x, Sum.elim D.leftStrand D.rightStrand x = e then D.hull (Sum.elim id id h.choose)
  else segment ℝ (D.tail e) (D.head e)

theorem quad_leftStrand (c : Fin D.numCrossings) : D.quad (D.leftStrand c) = D.hull c := by
  have h : ∃ x, Sum.elim D.leftStrand D.rightStrand x = D.leftStrand c := ⟨.inl c, rfl⟩
  rw [quad, dif_pos h, D.strands_injective (h.choose_spec.trans rfl : _ = Sum.elim D.leftStrand
    D.rightStrand (.inl c)), Sum.elim_inl, id]

theorem quad_rightStrand (c : Fin D.numCrossings) : D.quad (D.rightStrand c) = D.hull c := by
  have h : ∃ x, Sum.elim D.leftStrand D.rightStrand x = D.rightStrand c := ⟨.inr c, rfl⟩
  rw [quad, dif_pos h, D.strands_injective (h.choose_spec.trans rfl : _ = Sum.elim D.leftStrand
    D.rightStrand (.inr c)), Sum.elim_inr, id]

variable {D}

theorem IsPlain.quad {e : Fin D.numEdges} (h : D.IsPlain e) :
    D.quad e = segment ℝ (D.tail e) (D.head e) :=
  dif_neg fun ⟨x, hx⟩ => (D.isPlain_iff e).1 h x hx

variable (D)

theorem convex_quad (e : Fin D.numEdges) : Convex ℝ (D.quad e) := by
  rcases D.isPlain_or e with h | ⟨c, rfl | rfl⟩
  · rw [h.quad]; exact convex_segment _ _
  · rw [quad_leftStrand]; exact convex_convexHull ℝ _
  · rw [quad_rightStrand]; exact convex_convexHull ℝ _

/-- The ends of the first and of the last piece of a segment lie in its quadrilateral. -/
theorem piece_mem_quad (b : Bool) (e : Fin D.numEdges) :
    D.pieceTail (D.endPiece b e) ∈ D.quad e ∧ D.pieceHead (D.endPiece b e) ∈ D.quad e := by
  rcases D.isPlain_or e with h | ⟨c, rfl | rfl⟩
  · rw [h.quad, h.endPiece]
    exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  · rw [quad_leftStrand, endPiece_leftStrand]
    exact ⟨D.node_mem_hull c _, D.node_mem_hull c _⟩
  · rw [quad_rightStrand, endPiece_rightStrand]
    exact ⟨D.node_mem_hull c _, D.node_mem_hull c _⟩

/-- Segments that follow each other do not cross. -/
theorem not_strands_succEdge (c : Fin D.numCrossings) {e : Fin D.numEdges} :
    ¬ (e = D.leftStrand c ∧ D.succEdge e = D.rightStrand c) ∧
      ¬ (e = D.rightStrand c ∧ D.succEdge e = D.leftStrand c) := by
  obtain ⟨hdet, x, ⟨a, b, ha, hb, hab, hx⟩, a', b', ha', hb', hab', hx'⟩ := D.strands_cross c
  have h1 := congrArg Prod.fst (hx.trans hx'.symm)
  have h2 := congrArg Prod.snd (hx.trans hx'.symm)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  obtain rfl : b = 1 - a := by linarith
  obtain rfl : b' = 1 - a' := by linarith
  constructor <;> rintro ⟨rfl, h⟩
  · have ht := D.tail_succEdge (D.leftStrand c)
    rw [h] at ht
    rw [ht] at h1 h2 hdet
    refine hdet (mul_left_cancel₀ ha.ne' ?_)
    linear_combination (D.head (D.rightStrand c)).1 * h2 - (D.head (D.rightStrand c)).2 * h1 +
      (D.head (D.leftStrand c)).2 * h1 - (D.head (D.leftStrand c)).1 * h2
  · have ht := D.tail_succEdge (D.rightStrand c)
    rw [h] at ht
    rw [ht] at h1 h2 hdet
    refine hdet (mul_left_cancel₀ hb.ne' ?_)
    linear_combination (D.tail (D.rightStrand c)).1 * h2 - (D.tail (D.rightStrand c)).2 * h1 +
      (D.head (D.rightStrand c)).2 * h1 - (D.head (D.rightStrand c)).1 * h2

/-- The quadrilaterals of segments that follow each other have finitely many points in common. -/
theorem finite_quad_inter (e : Fin D.numEdges) : (D.quad e ∩ D.quad (D.succEdge e)).Finite := by
  have hne : e ≠ D.succEdge e := fun h => D.tail_ne_head e (by rw [← D.tail_succEdge, ← h])
  rcases D.isPlain_or e with he | ⟨c, hc⟩ <;> rcases D.isPlain_or (D.succEdge e) with hf | ⟨c', hc'⟩
  · rw [he.quad, hf.quad]
    exact ((toFinite _).inter_of_left _).subset (D.meet _ _ hne fun c =>
      ⟨fun h => (he c).1 h.1, fun h => (he c).2 h.2⟩)
  · have hq : D.quad (D.succEdge e) = D.hull c' := by
      rcases hc' with h | h <;> rw [h]
      exacts [D.quad_leftStrand c', D.quad_rightStrand c']
    rw [he.quad, hq, inter_comm]
    exact ((toFinite _).inter_of_left _).subset (D.quad_edge c' e (he c').1.symm (he c').2.symm)
  · have hq : D.quad e = D.hull c := by
      rcases hc with h | h <;> rw [h]
      exacts [D.quad_leftStrand c, D.quad_rightStrand c]
    rw [hf.quad, hq]
    exact ((toFinite _).inter_of_left _).subset (D.quad_edge c _ (hf c).1.symm (hf c).2.symm)
  · have hq : D.quad e = D.hull c := by
      rcases hc with h | h <;> rw [h]
      exacts [D.quad_leftStrand c, D.quad_rightStrand c]
    have hq' : D.quad (D.succEdge e) = D.hull c' := by
      rcases hc' with h | h <;> rw [h]
      exacts [D.quad_leftStrand c', D.quad_rightStrand c']
    have hcc : c ≠ c' := by
      rintro rfl
      rcases hc with h | h <;> rcases hc' with h' | h'
      · exact hne (h.trans h'.symm)
      · exact (D.not_strands_succEdge c).1 ⟨h, h'⟩
      · exact (D.not_strands_succEdge c).2 ⟨h, h'⟩
      · exact hne (h.trans h'.symm)
    rw [hq, hq']
    exact ((toFinite _).inter_of_left _).subset (D.quad_quad c c' hcc)

/-- The direction of a piece of a resolution. -/
noncomputable def pieceDir (x : D.Piece) : ℝ × ℝ := D.pieceHead x - D.pieceTail x

/-- The strand from the lower right crosses the strand from the lower left to its left. -/
theorem planeCross_strands_pos (c : Fin D.numCrossings) :
    0 < planeCross (D.dir (D.leftStrand c)) (D.dir (D.rightStrand c)) := by
  rcases D.strands c with ⟨h, hl, hr⟩ | ⟨h, hl, hr⟩
  · rw [hl, hr]
    exact h
  · rw [hl, hr]
    have := lt_of_le_of_ne (not_lt.1 h) (D.crosses c).1
    simp only [det2] at this
    simp only [planeCross, dir]
    linarith

/-- The ends of the left strand of a ladder lie on one side of the right strand, and the ends of the
right strand on one side of the left one. -/
theorem planeCross_pieceDir_pos (d : Bool) (c : Fin D.numCrossings) :
    0 < planeCross (D.pieceDir (D.endPiece d (D.leftStrand c))) (D.dir (D.rightStrand c)) ∧
      0 < planeCross (D.dir (D.leftStrand c)) (D.pieceDir (D.endPiece d (D.rightStrand c))) := by
  obtain ⟨-, x, ⟨a, b, ha, hb, hab, hx⟩, a', b', ha', hb', hab', hx'⟩ := D.strands_cross c
  have h1 := congrArg Prod.fst (hx.trans hx'.symm)
  have h2 := congrArg Prod.snd (hx.trans hx'.symm)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  obtain rfl : b = 1 - a := by linarith
  obtain rfl : b' = 1 - a' := by linarith
  have key : ∀ {x k : ℝ}, 0 < k →
      x = k * planeCross (D.dir (D.leftStrand c)) (D.dir (D.rightStrand c)) → 0 < x :=
    fun hk h => h ▸ mul_pos hk (D.planeCross_strands_pos c)
  rw [endPiece_leftStrand, endPiece_rightStrand]
  constructor <;> cases d
  · refine key (k := (3 - 2 * a) / 8) (by linarith) ?_
    simp [pieceDir, pieceHead, pieceTail, dir, node, ladderNode, ladderSource, ladderTarget,
      halfway, ladderCentre, planeCross]
    linear_combination (-1 / 4) *
      (((D.head (D.rightStrand c)).2 - (D.tail (D.rightStrand c)).2) * h1 -
        ((D.head (D.rightStrand c)).1 - (D.tail (D.rightStrand c)).1) * h2)
  · refine key (k := (1 + 2 * a) / 8) (by linarith) ?_
    simp [pieceDir, pieceHead, pieceTail, dir, node, ladderNode, ladderSource, ladderTarget,
      halfway, ladderCentre, planeCross]
    linear_combination (1 / 4) *
      (((D.head (D.rightStrand c)).2 - (D.tail (D.rightStrand c)).2) * h1 -
        ((D.head (D.rightStrand c)).1 - (D.tail (D.rightStrand c)).1) * h2)
  · refine key (k := (3 - 2 * a') / 8) (by linarith) ?_
    simp [pieceDir, pieceHead, pieceTail, dir, node, ladderNode, ladderSource, ladderTarget,
      halfway, ladderCentre, planeCross]
    linear_combination (-1 / 4) *
      (((D.head (D.leftStrand c)).2 - (D.tail (D.leftStrand c)).2) * h1 -
        ((D.head (D.leftStrand c)).1 - (D.tail (D.leftStrand c)).1) * h2)
  · refine key (k := (1 + 2 * a') / 8) (by linarith) ?_
    simp [pieceDir, pieceHead, pieceTail, dir, node, ladderNode, ladderSource, ladderTarget,
      halfway, ladderCentre, planeCross]
    linear_combination (1 / 4) * (((D.head (D.leftStrand c)).2 - (D.tail (D.leftStrand c)).2) * h1 -
      ((D.head (D.leftStrand c)).1 - (D.tail (D.leftStrand c)).1) * h2)

/-- Vectors in an open half-plane are not opposite. -/
theorem zero_notMem_segment_of_pos {x y : ℝ × ℝ} {a b : ℝ} (hx : 0 < a * x.1 + b * x.2)
    (hy : 0 < a * y.1 + b * y.2) : (0 : ℝ × ℝ) ∉ segment ℝ x y := by
  rintro ⟨s, t, hs, ht, hst, h0⟩
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  have h3 : s * (a * x.1 + b * x.2) + t * (a * y.1 + b * y.2) = 0 := by
    linear_combination a * h1 + b * h2
  rcases hs.eq_or_lt with rfl | hs
  · obtain rfl : t = 1 := by linarith
    linarith
  · nlinarith [mul_pos hs hx, mul_nonneg ht hy.le]

/-- The direction of the first or the last piece of a segment is not opposite to the segment. -/
theorem zero_notMem_segment_pieceDir (b : Bool) (e : Fin D.numEdges) :
    (0 : ℝ × ℝ) ∉ segment ℝ (D.dir e) (D.pieceDir (D.endPiece b e)) := by
  rcases D.isPlain_or e with he | ⟨c, rfl | rfl⟩
  · rw [he.endPiece, show D.pieceDir (.inl e) = D.dir e from rfl, segment_same]
    exact fun h => D.tail_ne_head e (sub_eq_zero.1 h.symm).symm
  · have h1 := D.planeCross_strands_pos c
    have h2 := (D.planeCross_pieceDir_pos b c).1
    rw [planeCross] at h1 h2
    exact zero_notMem_segment_of_pos (a := (D.dir (D.rightStrand c)).2)
      (b := -(D.dir (D.rightStrand c)).1) (by linarith) (by linarith)
  · have h1 := D.planeCross_strands_pos c
    have h2 := (D.planeCross_pieceDir_pos b c).2
    rw [planeCross] at h1 h2
    exact zero_notMem_segment_of_pos (a := -(D.dir (D.leftStrand c)).2)
      (b := (D.dir (D.leftStrand c)).1) (by linarith) (by linarith)

/-- From a point of a convex set lines run inside it in all directions between two such
directions. -/
theorem add_smul_mem_of_segment {Q : Set (ℝ × ℝ)} (hQ : Convex ℝ Q) {P d u x : ℝ × ℝ} {σ : ℝ}
    (hP : P ∈ Q) (hd : P + σ • d ∈ Q) (hu : P + σ • u ∈ Q) (hx : x ∈ segment ℝ d u) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P + (s * σ) • x ∈ Q := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  convert hQ hP (hQ hd hu ha hb hab) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s) using 1
  obtain rfl : a = 1 - b := by linarith
  module

/-- At the end of a segment the directions between the next segment and its first piece are not
opposite to those between the segment and its last piece. -/
theorem ne_neg_smul_of_mem_segment (e : Fin D.numEdges) {x y : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.dir e) (D.pieceDir (D.endPiece true e)))
    (hy : y ∈ segment ℝ (D.dir (D.succEdge e)) (D.pieceDir (D.endPiece false (D.succEdge e))))
    {t : ℝ} (ht : 0 ≤ t) : y ≠ -(t • x) := fun hxy => by
  have hy0 : y ≠ 0 := fun h => D.zero_notMem_segment_pieceDir false (D.succEdge e) (h ▸ hy)
  have ht' : 0 < t := ht.lt_of_ne fun h => hy0 (by rw [hxy, ← h, zero_smul, neg_zero])
  -- near the common end both lines run inside the quadrilaterals
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, D.head e + (s * -1) • x ∈ D.quad e := fun s hs => by
    have hP := (D.piece_mem_quad true e).2
    rw [pieceHead_endPiece] at hP
    refine add_smul_mem_of_segment (D.convex_quad e) hP ?_ ?_ hx hs
    · convert (D.piece_mem_quad false e).1 using 1
      rw [pieceTail_endPiece, dir]
      module
    · convert (D.piece_mem_quad true e).1 using 1
      rw [pieceDir, pieceHead_endPiece]
      module
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, D.head e + (s * 1) • y ∈ D.quad (D.succEdge e) := fun s hs => by
    have hP := (D.piece_mem_quad false (D.succEdge e)).1
    rw [pieceTail_endPiece, tail_succEdge] at hP
    refine add_smul_mem_of_segment (D.convex_quad _) hP ?_ ?_ hy hs
    · convert (D.piece_mem_quad true (D.succEdge e)).2 using 1
      rw [pieceHead_endPiece, dir, tail_succEdge]
      module
    · convert (D.piece_mem_quad false (D.succEdge e)).2 using 1
      rw [pieceDir, pieceTail_endPiece, tail_succEdge]
      module
  refine ((Ioc_infinite (lt_min one_pos (inv_pos.2 ht'))).image (f := fun s : ℝ => D.head e + s • y)
    fun s _ s' _ h => smul_left_injective ℝ hy0 (add_left_cancel h))
      ((D.finite_quad_inter e).subset ?_)
  rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rw [le_min_iff] at hs1
  refine ⟨?_, by simpa using h2 s ⟨hs0.le, hs1.1⟩⟩
  have h3 := h1 (s * t) ⟨by positivity, by rw [← le_div_iff₀ ht', one_div]; exact hs1.2⟩
  rwa [mul_neg_one, neg_smul, mul_smul, ← smul_neg, ← hxy] at h3

/-- **The turning at the end of a segment.**  A resolution turns at the end of a segment as the
diagram does, up to the angles between the segments and their last and first pieces. -/
theorem turnAngle_endPiece (e : Fin D.numEdges) :
    turnAngle (D.pieceDir (D.endPiece true e)) (D.pieceDir (D.endPiece false (D.succEdge e))) =
      turnAngle (D.dir e) (D.dir (D.succEdge e)) +
        turnAngle (D.dir (D.succEdge e)) (D.pieceDir (D.endPiece false (D.succEdge e))) -
        turnAngle (D.dir e) (D.pieceDir (D.endPiece true e)) :=
  turnAngle_eq_add_sub (D.zero_notMem_segment_pieceDir true e) fun _ hx _ hy _ ht =>
    D.ne_neg_smul_of_mem_segment e hx hy ht

end GlFoam.DrawnDiagram
