/-
Diagrams that fit a disc, with the segments in it cut.
-/
import Canon.Lemmas.FloerLinks.SameLink.CutDraws
import Canon.Lemmas.FloerLinks.SameLink.RepairedPosition
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Cuts inside a disc

A diagram that fits a disc and reaches its rim only at ends, with the corners of the crossings in
the disc inside it, may be cut at any parameters in the disc and left whole outside.

## Main definitions

* `FloerLinks.InnerMoves.IsInner`: such diagrams.
* `FloerLinks.InnerMoves.innerCuts`: the cuts of the segments in the disc alone.

## Main results

* `FloerLinks.InnerMoves.IsInner.point_mem_interior`: the inside of a segment in the disc.
* `FloerLinks.InnerMoves.IsInner.inDisc_crossing`: which crossings lie in the disc.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {S : Fin D.numEdges → Finset ℝ}

/-- The diagram fits the disc `U` with `m` crossings outside, reaches its rim only where it
leaves it, and the crossings in the disc have their corners inside it; crossings are apart. -/
structure IsInner (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : Prop where
  /-- It fits the disc. -/
  agree : AgreeOutside D D U m
  /-- Crossings are apart. -/
  apart : CrossingsApart D
  /-- The rim is reached at ends. -/
  rim : TouchesRimAtEnds D U
  /-- The corners of the crossings inside. -/
  corners_mem : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → corners D c ⊆ interior U

open Classical in
/-- The cuts of the segments in the disc; the others are whole. -/
def innerCuts (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (S : Fin D.numEdges → Finset ℝ)
    (e : Fin D.numEdges) : Finset ℝ :=
  if InDisc D U e then S e else {0, 1}

/-- Segments in the disc keep their cuts. -/
theorem innerCuts_of_inDisc {e : Fin D.numEdges} (he : InDisc D U e) :
    innerCuts D U S e = S e :=
  if_pos he

/-- Segments outside are whole. -/
theorem innerCuts_of_not_inDisc {e : Fin D.numEdges} (he : ¬InDisc D U e) :
    innerCuts D U S e = {0, 1} :=
  if_neg he

/-- The inner cuts are among the cuts. -/
theorem innerCuts_subset (hS : IsCuts D S) (e : Fin D.numEdges) : innerCuts D U S e ⊆ S e := by
  by_cases he : InDisc D U e
  · rw [innerCuts_of_inDisc he]
  · rw [innerCuts_of_not_inDisc he]
    simp [Finset.insert_subset_iff, hS.zero_mem e, hS.one_mem e]

/-- They are cuts. -/
theorem isCuts_innerCuts (hS : IsCuts D S) : IsCuts D (innerCuts D U S) where
  zero_mem e := by
    unfold innerCuts
    split_ifs
    exacts [hS.zero_mem e, Finset.mem_insert_self _ _]
  one_mem e := by
    unfold innerCuts
    split_ifs
    exacts [hS.one_mem e, by simp]
  subset e x hx := hS.subset e x (innerCuts_subset hS e hx)
  over_notMem c h := hS.over_notMem c (innerCuts_subset hS _ h)
  under_notMem c h := hS.under_notMem c (innerCuts_subset hS _ h)

namespace IsInner

variable (H : IsInner D U m)
include H

/-- The disc is strictly convex. -/
theorem strictConvex : StrictConvex ℝ U :=
  H.agree.1

/-- The diagram is uncoloured. -/
theorem uncoloured : D.IsUncoloured :=
  H.agree.2.2.2.1

/-- The diagram fits the disc. -/
theorem fits : FitsDisc D U m :=
  H.agree.2.2.2.2.2.1

/-- The points of a segment in the disc lie in it. -/
theorem point_mem {e : Fin D.numEdges} (he : InDisc D U e) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    point D e y ∈ U :=
  H.strictConvex.convex.segment_subset he.1 he.2 (mem_segment_iff.2 ⟨y, hy, rfl⟩)

/-- Between its ends a segment in the disc lies inside it. -/
theorem point_mem_interior {e : Fin D.numEdges} (he : InDisc D U e) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) : point D e y ∈ interior U := by
  refine H.strictConvex.openSegment_subset he.1 he.2 (D.tail_ne_head e) ?_
  rw [openSegment_eq_image_lineMap]
  exact mem_image_of_mem _ hy

/-- A segment outside misses the interior. -/
theorem notMem_interior {e : Fin D.numEdges} (he : ¬InDisc D U e) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (D.tail e) (D.head e)) : z ∉ interior U :=
  notMem_interior_of_not_inDisc H.fits he hz

/-- The segments of a crossing lie in the disc exactly when it is numbered from `m` on. -/
theorem inDisc_crossing (c : Fin D.numCrossings) :
    (InDisc D U (D.overEdge c) ↔ m ≤ (c : ℕ)) ∧ (InDisc D U (D.underEdge c) ↔ m ≤ (c : ℕ)) := by
  have key : ∀ e, (e = D.overEdge c ∨ e = D.underEdge c) → InDisc D U e → m ≤ (c : ℕ) := by
    intro e hce he
    by_contra hlt
    have hy : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    refine Set.eq_empty_iff_forall_notMem.1 (H.fits.2.2.1 c (not_le.1 hlt)) _
      ⟨?_, H.point_mem_interior he hy⟩
    refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ?_)
      (subset_convexHull ℝ _ ?_) (mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self hy, rfl⟩) <;>
    rcases hce with rfl | rfl <;> simp [corners]
  exact ⟨⟨key _ (.inl rfl), fun h => (H.fits.2.2.2 c h).1⟩,
    ⟨key _ (.inr rfl), fun h => (H.fits.2.2.2 c h).2⟩⟩

/-- The ends of the pieces of a crossing inside lie in the interior. -/
theorem pieceCorners_mem (hS : IsCuts D S) {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) :
    pieceCorners hS c ⊆ interior U := by
  have key : ∀ e, D.tail e ∈ interior U → D.head e ∈ interior U →
      ∀ y ∈ Icc (0 : ℝ) 1, point D e y ∈ interior U := fun e h₀ h₁ y hy =>
    H.strictConvex.convex.interior.segment_subset h₀ h₁ (mem_segment_iff.2 ⟨y, hy, rfl⟩)
  have hcor := H.corners_mem c hc
  have ho := hS.Icc_subset (hS.overPiece c)
  have hu := hS.Icc_subset (hS.underPiece c)
  have lo := (hS.piece_spec (hS.overPiece c)).2.2.2.2.1.le
  have lu := (hS.piece_spec (hS.underPiece c)).2.2.2.2.1.le
  have ko := key (D.overEdge c) (hcor (by simp [corners]))
    (hcor (by simp [corners]))
  have ku := key (D.underEdge c) (hcor (by simp [corners]))
    (hcor (by simp [corners]))
  rintro z (rfl | rfl | rfl | rfl)
  exacts [ko _ (ho ⟨le_rfl, lo⟩), ko _ (ho ⟨lo, le_rfl⟩), ku _ (hu ⟨le_rfl, lu⟩),
    ku _ (hu ⟨lu, le_rfl⟩)]

end IsInner

/-- A segment outside has one piece. -/
theorem innerCuts_ends (hS : IsCuts D S) {P : Fin (cutPieces D (innerCuts D U S)).card}
    (hP : ¬InDisc D U (parent P)) : start P = 0 ∧ stop P = 1 := by
  obtain ⟨hm, h0, h1, hm', hl, -, -⟩ := (isCuts_innerCuts (U := U) hS).piece_spec P
  rw [innerCuts_of_not_inDisc hP] at hm hm'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
  constructor
  · exact hm.resolve_right h1.ne
  · exact hm'.resolve_left (h0.trans_lt hl).ne'

end FloerLinks.InnerMoves
