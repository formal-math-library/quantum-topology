/-
Drawn diagrams with their segments cut.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.SameLink.CrossParam
import Canon.Lemmas.FloerLinks.SameLink.CutPoints
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Mathlib.Data.Fintype.Sigma

/-!
# Cut diagrams

Cutting the segments of a drawn diagram at finitely many parameters, none at a crossing, gives a
diagram with the same crossings, each formed by the pieces around it.  Segments in crossings may
be cut too, so their crossing pieces can be as short as wished.

## Main definitions

* `FloerLinks.SameLink.IsCuts`: admissible parameters.
* `FloerLinks.SameLink.cutDiagram`: the cut diagram.

## Main results

* `FloerLinks.SameLink.exists_piece`: every interval between cuts is a piece, one only.
* `FloerLinks.SameLink.crossingsApart_cutDiagram`: crossings stay apart.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ}

/-- Parameters at which the segments may be cut: the ends are among them and no crossing is. -/
structure IsCuts (D : DrawnDiagram) (S : Fin D.numEdges → Finset ℝ) : Prop where
  /-- The tail is a cut. -/
  zero_mem : ∀ e, (0 : ℝ) ∈ S e
  /-- The head is a cut. -/
  one_mem : ∀ e, (1 : ℝ) ∈ S e
  /-- Cuts lie on the segment. -/
  subset : ∀ e, ∀ x ∈ S e, x ∈ Icc (0 : ℝ) 1
  /-- No over segment is cut at its crossing. -/
  over_notMem : ∀ c, overParam D c ∉ S (D.overEdge c)
  /-- No under segment is cut at its crossing. -/
  under_notMem : ∀ c, underParam D c ∉ S (D.underEdge c)

/-- The pieces, each given by its segment and the cut at its start. -/
def cutPieces (D : DrawnDiagram) (S : Fin D.numEdges → Finset ℝ) :
    Finset (Σ _ : Fin D.numEdges, ℝ) :=
  Finset.univ.sigma fun e => (S e).erase 1

/-- The segment of which a piece is cut. -/
def parent (q : Fin (cutPieces D S).card) : Fin D.numEdges :=
  ((cutPieces D S).equivFin.symm q).1.1

/-- The parameter at which a piece starts. -/
def start (q : Fin (cutPieces D S).card) : ℝ :=
  ((cutPieces D S).equivFin.symm q).1.2

/-- The parameter at which a piece stops. -/
def stop (q : Fin (cutPieces D S).card) : ℝ :=
  nextCut (S (parent q)) (start q)

/-- The piece of the segment `e` that starts at `x`. -/
def pieceFrom (e : Fin D.numEdges) (x : ℝ) (hx : x ∈ S e) (hx1 : x ≠ 1) :
    Fin (cutPieces D S).card :=
  (cutPieces D S).equivFin ⟨⟨e, x⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
    Finset.mem_erase.2 ⟨hx1, hx⟩⟩⟩

/-- The segment of the piece from `x`. -/
@[simp]
theorem parent_pieceFrom (e : Fin D.numEdges) (x : ℝ) (hx : x ∈ S e) (hx1 : x ≠ 1) :
    parent (pieceFrom e x hx hx1) = e := by
  simp [parent, pieceFrom]

/-- The start of the piece from `x`. -/
@[simp]
theorem start_pieceFrom (e : Fin D.numEdges) (x : ℝ) (hx : x ∈ S e) (hx1 : x ≠ 1) :
    start (pieceFrom e x hx hx1) = x := by
  simp [start, pieceFrom]

/-- Pieces with one segment and one start are equal. -/
theorem piece_ext {q q' : Fin (cutPieces D S).card} (hp : parent q = parent q')
    (hs : start q = start q') : q = q' := by
  refine (cutPieces D S).equivFin.symm.injective (Subtype.ext ?_)
  exact Sigma.ext hp (heq_of_eq hs)

namespace IsCuts

variable (hS : IsCuts D S)
include hS

/-- A piece starts at a cut before one, and stops at the following one. -/
theorem piece_spec (q : Fin (cutPieces D S).card) :
    start q ∈ S (parent q) ∧ 0 ≤ start q ∧ start q < 1 ∧ stop q ∈ S (parent q) ∧
      start q < stop q ∧ stop q ≤ 1 ∧ ∀ y ∈ S (parent q), y ≤ start q ∨ stop q ≤ y := by
  have h := (Finset.mem_sigma.1 ((cutPieces D S).equivFin.symm q).2).2
  have hm : start q ∈ S (parent q) := Finset.mem_of_mem_erase h
  have h1 : start q < 1 := lt_of_le_of_ne (hS.subset _ _ hm).2 (Finset.ne_of_mem_erase h)
  obtain ⟨a, b, c⟩ := nextCut_spec (hS.one_mem (parent q)) h1
  exact ⟨hm, (hS.subset _ _ hm).1, h1, a, b, (hS.subset _ _ a).2, c⟩

/-- The parameters of a piece lie on its segment. -/
theorem Icc_subset (q : Fin (cutPieces D S).card) : Icc (start q) (stop q) ⊆ Icc (0 : ℝ) 1 := by
  obtain ⟨-, h0, -, -, -, h1, -⟩ := hS.piece_spec q
  exact Set.Icc_subset_Icc h0 h1

/-- Two pieces of one segment with a common parameter are one piece or neighbours. -/
theorem eq_or_stop_eq_start {q q' : Fin (cutPieces D S).card} (hp : parent q = parent q') {a : ℝ}
    (ha : a ∈ Icc (start q) (stop q)) (ha' : a ∈ Icc (start q') (stop q')) :
    q = q' ∨ a = stop q ∧ a = start q' ∨ a = start q ∧ a = stop q' := by
  obtain ⟨hm, -, -, -, -, -, hb⟩ := hS.piece_spec q
  obtain ⟨hm', -, -, -, -, -, hb'⟩ := hS.piece_spec q'
  rcases lt_trichotomy (start q) (start q') with h | h | h
  · have h' := (hb _ (hp ▸ hm')).resolve_left (not_le.2 h)
    exact Or.inr (Or.inl ⟨le_antisymm ha.2 (h'.trans ha'.1), le_antisymm (ha.2.trans h') ha'.1⟩)
  · exact Or.inl (piece_ext hp h)
  · have h' := (hb' _ (hp ▸ hm)).resolve_left (not_le.2 h)
    exact Or.inr (Or.inr ⟨le_antisymm (ha'.2.trans h') ha.1, le_antisymm ha'.2 (h'.trans ha.1)⟩)

/-- At an end of its segment a piece has an end. -/
theorem eq_start_or_stop {q : Fin (cutPieces D S).card} {a : ℝ}
    (ha : a ∈ Icc (start q) (stop q)) (h : a = 0 ∨ a = 1) : a = start q ∨ a = stop q := by
  obtain ⟨-, h0, -, -, -, h1, -⟩ := hS.piece_spec q
  rcases h with rfl | rfl
  · exact Or.inl (le_antisymm h0 ha.1)
  · exact Or.inr (le_antisymm ha.2 h1)

/-- The piece of the over segment around the crossing. -/
def overPiece (c : Fin D.numCrossings) : Fin (cutPieces D S).card :=
  pieceFrom (D.overEdge c) (lastCut (S (D.overEdge c)) (overParam D c))
    (lastCut_spec (hS.zero_mem _) (overParam_mem c).1).1
    ((lastCut_spec (hS.zero_mem _) (overParam_mem c).1).2.1.trans (overParam_mem c).2).ne

/-- The piece of the under segment around the crossing. -/
def underPiece (c : Fin D.numCrossings) : Fin (cutPieces D S).card :=
  pieceFrom (D.underEdge c) (lastCut (S (D.underEdge c)) (underParam D c))
    (lastCut_spec (hS.zero_mem _) (underParam_mem c).1).1
    ((lastCut_spec (hS.zero_mem _) (underParam_mem c).1).2.1.trans (underParam_mem c).2).ne

/-- The segment of the over piece. -/
@[simp]
theorem parent_overPiece (c : Fin D.numCrossings) : parent (hS.overPiece c) = D.overEdge c :=
  parent_pieceFrom ..

/-- The segment of the under piece. -/
@[simp]
theorem parent_underPiece (c : Fin D.numCrossings) : parent (hS.underPiece c) = D.underEdge c :=
  parent_pieceFrom ..

/-- The over piece holds the crossing inside. -/
theorem overParam_mem_Ioo (c : Fin D.numCrossings) :
    overParam D c ∈ Ioo (start (hS.overPiece c)) (stop (hS.overPiece c)) := by
  obtain ⟨hm, hl, hb⟩ := lastCut_spec (hS.zero_mem (D.overEdge c)) (overParam_mem c).1
  obtain ⟨-, -, -, a, b, -, -⟩ := hS.piece_spec (hS.overPiece c)
  simp only [overPiece, stop, parent_pieceFrom, start_pieceFrom] at a b ⊢
  exact ⟨hl, lt_of_le_of_ne ((hb _ a).resolve_left (not_le.2 b))
    fun h => hS.over_notMem c (h ▸ a)⟩

/-- The under piece holds the crossing inside. -/
theorem underParam_mem_Ioo (c : Fin D.numCrossings) :
    underParam D c ∈ Ioo (start (hS.underPiece c)) (stop (hS.underPiece c)) := by
  obtain ⟨hm, hl, hb⟩ := lastCut_spec (hS.zero_mem (D.underEdge c)) (underParam_mem c).1
  obtain ⟨-, -, -, a, b, -, -⟩ := hS.piece_spec (hS.underPiece c)
  simp only [underPiece, stop, parent_pieceFrom, start_pieceFrom] at a b ⊢
  exact ⟨hl, lt_of_le_of_ne ((hb _ a).resolve_left (not_le.2 b))
    fun h => hS.under_notMem c (h ▸ a)⟩

/-- A piece with the over parameter of a crossing on its segment is the over piece. -/
theorem eq_overPiece {q : Fin (cutPieces D S).card} {c : Fin D.numCrossings}
    (hp : parent q = D.overEdge c) (ha : overParam D c ∈ Icc (start q) (stop q)) :
    q = hS.overPiece c := by
  have h := hS.overParam_mem_Ioo c
  rcases hS.eq_or_stop_eq_start (hp.trans (hS.parent_overPiece c).symm) ha
      (Ioo_subset_Icc_self h) with h' | ⟨-, h'⟩ | ⟨-, h'⟩
  exacts [h', absurd h' h.1.ne', absurd h' h.2.ne]

/-- A piece with the under parameter of a crossing on its segment is the under piece. -/
theorem eq_underPiece {q : Fin (cutPieces D S).card} {c : Fin D.numCrossings}
    (hp : parent q = D.underEdge c) (ha : underParam D c ∈ Icc (start q) (stop q)) :
    q = hS.underPiece c := by
  have h := hS.underParam_mem_Ioo c
  rcases hS.eq_or_stop_eq_start (hp.trans (hS.parent_underPiece c).symm) ha
      (Ioo_subset_Icc_self h) with h' | ⟨-, h'⟩ | ⟨-, h'⟩
  exacts [h', absurd h' h.1.ne', absurd h' h.2.ne]

/-- The piece after a piece. -/
def nextPiece (q : Fin (cutPieces D S).card) : Fin (cutPieces D S).card :=
  if h : stop q = 1 then pieceFrom (D.succEdge (parent q)) 0 (hS.zero_mem _) zero_ne_one
  else pieceFrom (parent q) (stop q) (hS.piece_spec q).2.2.2.1 h

/-- The next piece starts where a piece stops. -/
theorem point_start_nextPiece (q : Fin (cutPieces D S).card) :
    point D (parent (hS.nextPiece q)) (start (hS.nextPiece q)) =
      point D (parent q) (stop q) := by
  unfold nextPiece
  split_ifs with h
  · rw [parent_pieceFrom, start_pieceFrom, h, point_zero, point_one]
    exact D.tail_succEdge _
  · rw [parent_pieceFrom, start_pieceFrom]

/-- Pieces that start at one point are equal. -/
theorem start_injective {q q' : Fin (cutPieces D S).card}
    (h : point D (parent q) (start q) = point D (parent q') (start q')) : q = q' := by
  obtain ⟨hm, h0, h1, -⟩ := hS.piece_spec q
  obtain ⟨hm', h0', h1', -⟩ := hS.piece_spec q'
  rcases eq_or_ne (parent q) (parent q') with hp | hp
  · exact piece_ext hp (point_injective _ (h.trans (by rw [hp])))
  · rcases point_eq_cases hp ⟨h0, h1.le⟩ ⟨h0', h1'.le⟩ h with ⟨hs, hs'⟩ |
      ⟨c, ⟨e₁, -, e₂, -⟩ | ⟨e₁, -, e₂, -⟩⟩
    · rw [hs.resolve_right h1.ne, hs'.resolve_right h1'.ne, point_zero, point_zero] at h
      obtain ⟨z, hz, -⟩ := D.existsUnique_prev (parent q)
      exact absurd ((D.existsUnique_next z).unique hz.symm (h.symm.trans hz.symm)) hp
    · exact absurd (e₁ ▸ e₂ ▸ hm) (hS.over_notMem c)
    · exact absurd (e₁ ▸ e₂ ▸ hm) (hS.under_notMem c)

/-- Pieces that stop at one point are equal. -/
theorem stop_injective {q q' : Fin (cutPieces D S).card}
    (h : point D (parent q) (stop q) = point D (parent q') (stop q')) : q = q' := by
  obtain ⟨-, h0, -, hm, hl, h1, -⟩ := hS.piece_spec q
  obtain ⟨-, h0', -, -, hl', h1', -⟩ := hS.piece_spec q'
  rcases eq_or_ne (parent q) (parent q') with hp | hp
  · have he : stop q = stop q' := point_injective _ (h.trans (by rw [hp]))
    rcases hS.eq_or_stop_eq_start hp (right_mem_Icc.2 hl.le) ⟨he ▸ hl'.le, he.le⟩ with
      h' | ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h', absurd (he.symm.trans h') hl'.ne', absurd h' hl.ne']
  · rcases point_eq_cases hp ⟨h0.trans hl.le, h1⟩ ⟨h0'.trans hl'.le, h1'⟩ h with
      ⟨hs, hs'⟩ | ⟨c, ⟨e₁, -, e₂, -⟩ | ⟨e₁, -, e₂, -⟩⟩
    · rw [hs.resolve_left (by linarith), hs'.resolve_left (by linarith), point_one,
        point_one] at h
      exact absurd (D.head_injective h) hp
    · exact absurd (e₁ ▸ e₂ ▸ hm) (hS.over_notMem c)
    · exact absurd (e₁ ▸ e₂ ▸ hm) (hS.under_notMem c)

/-- Every piece follows one. -/
theorem nextPiece_bijective : Function.Bijective hS.nextPiece :=
  Finite.injective_iff_bijective.1 fun q q' h => hS.stop_injective <| by
    rw [← hS.point_start_nextPiece q, ← hS.point_start_nextPiece q', h]

/-- The next piece lies on the same segment or on the following one. -/
theorem parent_nextPiece (q : Fin (cutPieces D S).card) :
    parent (hS.nextPiece q) = parent q ∨ parent (hS.nextPiece q) = D.succEdge (parent q) := by
  unfold nextPiece
  split_ifs
  exacts [Or.inr (parent_pieceFrom ..), Or.inl (parent_pieceFrom ..)]

end IsCuts

/-- The ends of the pieces around a crossing. -/
def pieceCorners (hS : IsCuts D S) (c : Fin D.numCrossings) : Set (ℝ × ℝ) :=
  {point D (D.overEdge c) (start (hS.overPiece c)), point D (D.overEdge c) (stop (hS.overPiece c)),
    point D (D.underEdge c) (start (hS.underPiece c)),
    point D (D.underEdge c) (stop (hS.underPiece c))}

namespace IsCuts

variable (hS : IsCuts D S)
include hS

/-- The quadrilateral of the pieces lies in that of the segments. -/
theorem hull_subset (c : Fin D.numCrossings) :
    convexHull ℝ (pieceCorners hS c) ⊆ convexHull ℝ (corners D c) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  have hsub : ∀ (e : Fin D.numEdges) (q : Fin (cutPieces D S).card),
      D.tail e ∈ corners D c → D.head e ∈ corners D c →
      point D e (start q) ∈ convexHull ℝ (corners D c) ∧
        point D e (stop q) ∈ convexHull ℝ (corners D c) := by
    intro e q ht hh
    obtain ⟨-, h0, h1, -, hl, h1', -⟩ := hS.piece_spec q
    have h := (convex_convexHull ℝ (corners D c)).segment_subset
      (subset_convexHull ℝ _ ht) (subset_convexHull ℝ _ hh)
    exact ⟨h (mem_segment_iff.2 ⟨_, ⟨h0, h1.le⟩, rfl⟩),
      h (mem_segment_iff.2 ⟨_, ⟨h0.trans hl.le, h1'⟩, rfl⟩)⟩
  rintro z (rfl | rfl | rfl | rfl)
  exacts [(hsub _ _ (by simp [corners]) (by simp [corners])).1,
    (hsub _ _ (by simp [corners]) (by simp [corners])).2,
    (hsub _ _ (by simp [corners]) (by simp [corners])).1,
    (hsub _ _ (by simp [corners]) (by simp [corners])).2]

/-- On the over segment the quadrilateral of the pieces holds the over piece only. -/
theorem mem_overPiece_of_mem_hull {c : Fin D.numCrossings} {r : ℝ}
    (hr : point D (D.overEdge c) r ∈ convexHull ℝ (pieceCorners hS c)) :
    r ∈ Icc (start (hS.overPiece c)) (stop (hS.overPiece c)) :=
  mem_branch_of_mem_hull (D.crosses c).1 (point_overParam c)
    (Ioo_subset_Icc_self (hS.overParam_mem_Ioo c)) hr

/-- On the under segment the quadrilateral of the pieces holds the under piece only. -/
theorem mem_underPiece_of_mem_hull {c : Fin D.numCrossings} {r : ℝ}
    (hr : point D (D.underEdge c) r ∈ convexHull ℝ (pieceCorners hS c)) :
    r ∈ Icc (start (hS.underPiece c)) (stop (hS.underPiece c)) := by
  refine mem_branch_of_mem_hull (f := D.overEdge c) (a' := start (hS.overPiece c))
    (b' := stop (hS.overPiece c)) ?_ (point_overParam c).symm
    (Ioo_subset_Icc_self (hS.underParam_mem_Ioo c)) ?_
  · have h := (D.crosses c).1
    simp only [det2] at h ⊢
    exact fun h' => h (by linarith)
  · refine convexHull_mono ?_ hr
    simp only [pieceCorners, Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or, or_true, and_self]

/-- An end of a segment of a crossing in the quadrilateral of the pieces is a corner of it. -/
theorem mem_pieceCorners_of_mem_corners {c : Fin D.numCrossings} {z : ℝ × ℝ}
    (hz : z ∈ convexHull ℝ (pieceCorners hS c)) (hz' : z ∈ corners D c) :
    z ∈ pieceCorners hS c := by
  rcases hz' with rfl | rfl | rfl | rfl
  · rw [← point_zero] at hz ⊢
    rcases hS.eq_start_or_stop (hS.mem_overPiece_of_mem_hull hz) (Or.inl rfl) with h | h <;>
      rw [h] <;> simp [pieceCorners]
  · rw [← point_one] at hz ⊢
    rcases hS.eq_start_or_stop (hS.mem_overPiece_of_mem_hull hz) (Or.inr rfl) with h | h <;>
      rw [h] <;> simp [pieceCorners]
  · rw [← point_zero] at hz ⊢
    rcases hS.eq_start_or_stop (hS.mem_underPiece_of_mem_hull hz) (Or.inl rfl) with h | h <;>
      rw [h] <;> simp [pieceCorners]
  · rw [← point_one] at hz ⊢
    rcases hS.eq_start_or_stop (hS.mem_underPiece_of_mem_hull hz) (Or.inr rfl) with h | h <;>
      rw [h] <;> simp [pieceCorners]

/-- A common point of a piece and the quadrilateral of the pieces of a crossing it is not in. -/
theorem hull_inter_piece {c : Fin D.numCrossings} {q : Fin (cutPieces D S).card}
    (ho : q ≠ hS.overPiece c) (hu : q ≠ hS.underPiece c) {a : ℝ}
    (ha : a ∈ Icc (start q) (stop q))
    (hz : point D (parent q) a ∈ convexHull ℝ (pieceCorners hS c)) :
    point D (parent q) a ∈ pieceCorners hS c ∧ (a = start q ∨ a = stop q) := by
  have ha₀ := hS.Icc_subset q ha
  by_cases hpo : parent q = D.overEdge c
  · have h := hS.mem_overPiece_of_mem_hull (hpo ▸ hz)
    rcases hS.eq_or_stop_eq_start (hpo.trans (hS.parent_overPiece c).symm) ha h with
      h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact absurd h' ho
    · exact ⟨by rw [hpo, h₂]; simp [pieceCorners], Or.inr h₁⟩
    · exact ⟨by rw [hpo, h₂]; simp [pieceCorners], Or.inl h₁⟩
  by_cases hpu : parent q = D.underEdge c
  · have h := hS.mem_underPiece_of_mem_hull (hpu ▸ hz)
    rcases hS.eq_or_stop_eq_start (hpu.trans (hS.parent_underPiece c).symm) ha h with
      h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact absurd h' hu
    · exact ⟨by rw [hpu, h₂]; simp [pieceCorners], Or.inr h₁⟩
    · exact ⟨by rw [hpu, h₂]; simp [pieceCorners], Or.inl h₁⟩
  obtain ⟨h₁, h₂⟩ := D.quad_edge c (parent q) hpo hpu
    ⟨hS.hull_subset c hz, mem_segment_iff.2 ⟨a, ha₀, rfl⟩⟩
  refine ⟨hS.mem_pieceCorners_of_mem_corners hz h₁, hS.eq_start_or_stop ha ?_⟩
  rcases h₂ with h₂ | h₂
  · exact Or.inl (point_injective _ (h₂.trans (point_zero _).symm))
  · exact Or.inr (point_injective _ (h₂.trans (point_one _).symm))

end IsCuts

/-- A point between two points of a segment. -/
theorem segment_point {e : Fin D.numEdges} {a b : ℝ} (hab : a ≤ b) :
    segment ℝ (point D e a) (point D e b) = point D e '' Icc a b := by
  rw [← segment_eq_Icc hab]
  exact (image_segment ℝ (AffineMap.lineMap (D.tail e) (D.head e)) a b).symm

/-- The diagram with its segments cut. -/
def cutDiagram (D : DrawnDiagram) (S : Fin D.numEdges → Finset ℝ) (hS : IsCuts D S) :
    DrawnDiagram where
  numEdges := (cutPieces D S).card
  tail q := point D (parent q) (start q)
  head q := point D (parent q) (stop q)
  colour q := D.colour (parent q)
  colour_pos _ := D.colour_pos _
  tail_ne_head q h := (hS.piece_spec q).2.2.2.2.1.ne (point_injective _ h)
  existsUnique_next q := ⟨hS.nextPiece q, hS.point_start_nextPiece q, fun _ h =>
    hS.start_injective (h.trans (hS.point_start_nextPiece q).symm)⟩
  existsUnique_prev q := by
    obtain ⟨z, rfl⟩ := hS.nextPiece_bijective.2 q
    exact ⟨z, (hS.point_start_nextPiece z).symm, fun _ h =>
      hS.stop_injective (h.trans (hS.point_start_nextPiece z))⟩
  colour_next q q' h := by
    obtain rfl := hS.start_injective (h.trans (hS.point_start_nextPiece q).symm)
    rcases hS.parent_nextPiece q with h' | h' <;> rw [h']
    exact D.colour_next _ _ (D.tail_succEdge _)
  numCrossings := D.numCrossings
  overEdge := hS.overPiece
  underEdge := hS.underPiece
  crossing_injective := by
    rintro (c | c) (d | d) h <;> have h' := congrArg parent h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, IsCuts.parent_overPiece,
        IsCuts.parent_underPiece] at h'
    · exact congrArg _ (Sum.inl_injective (D.crossing_injective (a₁ := .inl c) (a₂ := .inl d) h'))
    · exact absurd (D.crossing_injective (a₁ := .inl c) (a₂ := .inr d) h') Sum.inl_ne_inr
    · exact absurd (D.crossing_injective (a₁ := .inr c) (a₂ := .inl d) h') Sum.inr_ne_inl
    · exact congrArg _ (Sum.inr_injective (D.crossing_injective (a₁ := .inr c) (a₂ := .inr d) h'))
  crosses c := by
    have ho := hS.overParam_mem_Ioo c
    have hu := hS.underParam_mem_Ioo c
    simp only [IsCuts.parent_overPiece, IsCuts.parent_underPiece]
    refine ⟨?_, point D (D.overEdge c) (overParam D c), ?_, ?_⟩
    · simp only [point_eq, add_sub_add_left_eq_sub, ← sub_smul, det2_smul_smul]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (ho.1.trans ho.2).ne')
        (sub_ne_zero.2 (hu.1.trans hu.2).ne')) (D.crosses c).1
    · rw [point, point, point, ← image_openSegment, openSegment_eq_Ioo (ho.1.trans ho.2)]
      exact mem_image_of_mem _ ho
    · rw [point_overParam, point, point, point, ← image_openSegment,
        openSegment_eq_Ioo (hu.1.trans hu.2)]
      exact mem_image_of_mem _ hu
  meet q q' hne hc := by
    rw [segment_point (hS.piece_spec q).2.2.2.2.1.le,
      segment_point (hS.piece_spec q').2.2.2.2.1.le]
    rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
    have key : (a = start q ∨ a = stop q) ∧ (b = start q' ∨ b = stop q') := by
      rcases eq_or_ne (parent q) (parent q') with hp | hp
      · obtain rfl : a = b := point_injective (parent q) (hab.symm.trans (by rw [hp]))
        rcases hS.eq_or_stop_eq_start hp ha hb with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        exacts [absurd h hne, ⟨Or.inr h₁, Or.inl h₂⟩, ⟨Or.inl h₁, Or.inr h₂⟩]
      · rcases point_eq_cases hp (hS.Icc_subset q ha) (hS.Icc_subset q' hb) hab.symm with
          ⟨h, h'⟩ | ⟨c, ⟨e₁, e₂, e₃, e₄⟩ | ⟨e₁, e₂, e₃, e₄⟩⟩
        · exact ⟨hS.eq_start_or_stop ha h, hS.eq_start_or_stop hb h'⟩
        · exact absurd ⟨(hS.eq_overPiece e₁ (e₃ ▸ ha)).symm,
            (hS.eq_underPiece e₂ (e₄ ▸ hb)).symm⟩ (hc c).1
        · exact absurd ⟨(hS.eq_overPiece e₂ (e₄ ▸ hb)).symm,
            (hS.eq_underPiece e₁ (e₃ ▸ ha)).symm⟩ (hc c).2
    constructor
    · rcases key.1 with rfl | rfl <;> simp
    · rw [← hab]
      rcases key.2 with rfl | rfl <;> simp
  quad_edge c q ho hu := by
    simp only [IsCuts.parent_overPiece, IsCuts.parent_underPiece]
    rw [segment_point (hS.piece_spec q).2.2.2.2.1.le]
    rintro _ ⟨hz, a, ha, rfl⟩
    obtain ⟨h₁, h₂⟩ := hS.hull_inter_piece ho hu ha hz
    exact ⟨h₁, by rcases h₂ with rfl | rfl <;> simp⟩
  quad_quad c c' hne := by
    simp only [IsCuts.parent_overPiece, IsCuts.parent_underPiece]
    rintro z ⟨hz, hz'⟩
    obtain ⟨h, h'⟩ := D.quad_quad c c' hne ⟨hS.hull_subset c hz, hS.hull_subset c' hz'⟩
    exact ⟨hS.mem_pieceCorners_of_mem_corners hz h,
      hS.mem_pieceCorners_of_mem_corners hz' h'⟩

variable {hS : IsCuts D S}

/-- Every interval between neighbouring cuts is a piece. -/
theorem exists_piece (hS : IsCuts D S) (e : Fin D.numEdges) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ q : Fin (cutPieces D S).card, parent q = e ∧ x ∈ Icc (start q) (stop q) := by
  rcases hx.1.eq_or_lt with rfl | h
  · refine ⟨pieceFrom e 0 (hS.zero_mem e) zero_ne_one, parent_pieceFrom .., ?_⟩
    have h' := hS.piece_spec (pieceFrom e 0 (hS.zero_mem e) zero_ne_one)
    simp only [start_pieceFrom] at h' ⊢
    exact ⟨le_rfl, h'.2.2.2.2.1.le⟩
  · obtain ⟨hm, hl, hb⟩ := lastCut_spec (hS.zero_mem e) h
    refine ⟨pieceFrom e _ hm (hl.trans_le hx.2).ne, parent_pieceFrom .., ?_⟩
    have h' := hS.piece_spec (pieceFrom e _ hm (hl.trans_le hx.2).ne)
    simp only [parent_pieceFrom, start_pieceFrom] at h' ⊢
    exact ⟨hl.le, (hb _ h'.2.2.2.1).resolve_left (not_le.2 h'.2.2.2.2.1)⟩

/-- Pieces of plain segments are plain. -/
theorem isPlain_of_parent {q : Fin (cutPieces D S).card} (h : D.IsPlain (parent q)) :
    (cutDiagram D S hS).IsPlain q := fun c =>
  ⟨fun e => (h c).1 ((hS.parent_overPiece c).symm.trans (congrArg parent e)),
    fun e => (h c).2 ((hS.parent_underPiece c).symm.trans (congrArg parent e))⟩

/-- Colours are kept. -/
theorem isUncoloured_cutDiagram (hD : D.IsUncoloured) : (cutDiagram D S hS).IsUncoloured :=
  fun q => hD (parent q)

/-- On each segment one piece at most is in a crossing. -/
theorem eq_of_parent_eq {q q' : Fin (cutPieces D S).card}
    (h : ¬(cutDiagram D S hS).IsPlain q) (h' : ¬(cutDiagram D S hS).IsPlain q')
    (hp : parent q = parent q') : q = q' := by
  have key : ∀ {r : Fin (cutPieces D S).card}, ¬(cutDiagram D S hS).IsPlain r →
      ∃ x : Fin D.numCrossings ⊕ Fin D.numCrossings, r = Sum.elim hS.overPiece hS.underPiece x ∧
        parent r = Sum.elim D.overEdge D.underEdge x := by
    intro r hr
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hr
    obtain ⟨c, hc | hc⟩ := hr
    · exact ⟨.inl c, hc.symm, hc ▸ hS.parent_overPiece c⟩
    · exact ⟨.inr c, hc.symm, hc ▸ hS.parent_underPiece c⟩
  obtain ⟨x, rfl, hx⟩ := key h
  obtain ⟨y, rfl, hy⟩ := key h'
  rw [D.crossing_injective (hx.symm.trans (hp.trans hy))]

/-- Crossings stay apart. -/
theorem crossingsApart_cutDiagram (hD : CrossingsApart D) :
    CrossingsApart (cutDiagram D S hS) := by
  intro q q' hf
  obtain rfl := hS.start_injective (hf.trans (hS.point_start_nextPiece q).symm)
  rcases hS.parent_nextPiece q with h | h
  · refine or_iff_not_and_not.2 fun ⟨hq, hq'⟩ => (cutDiagram D S hS).tail_ne_head q ?_
    rw [← eq_of_parent_eq hq hq' h.symm] at hf
    exact hf
  · exact (hD _ _ (by rw [h]; exact D.tail_succEdge _)).imp isPlain_of_parent isPlain_of_parent

end FloerLinks.SameLink
