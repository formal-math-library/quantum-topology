/-
The unions of faces of the reflected code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Loop
import Canon.Lemmas.FloerTheory.DiagonalPiece.Patterns

/-!
# Unions of faces of the reflected code

A union of faces of the new code away from the base point consists of a union of faces of the old
code and of inner cells of the piece, the cells on the right being those of its labels.

## Main definitions

* `FloerTheory.DiagonalPiece.joinRegion`: the set with given parts.
* `FloerTheory.DiagonalPiece.oldHalf`, `FloerTheory.DiagonalPiece.cellsOf`: the parts.

## Main statements

* `FloerTheory.DiagonalPiece.isFaceUnion_joinRegion`, `FloerTheory.DiagonalPiece.joinRegion_parts`:
  the correspondence.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CodeGluing HeegaardFloer

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ S₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2}
  {T : Finset (Fin 4 × Fin 4)} {S : Finset (Fin (m + 8) × ZMod 4)}

/-- The set of corners with given parts. -/
def joinRegion (p₀ : Fin m) (S₀ : Finset (Fin m × ZMod 4)) (T : Finset (Fin 4 × Fin 4)) :
    Finset (Fin (m + 8) × ZMod 4) :=
  Finset.univ.filter fun d =>
    Sum.elim (fun p => decide (if p = p₀ then cornerCell (topCorner d.2).1 (topCorner d.2).2 ∈ T
        else (p, -d.2) ∈ S₀))
      (fun q => decide (cornerCell q d.2 ∈ T)) (point.symm d.1) = true

/-- The old corners whose images lie in a set. -/
def oldHalf (p₀ : Fin m) (S : Finset (Fin (m + 8) × ZMod 4)) : Finset (Fin m × ZMod 4) :=
  Finset.univ.filter fun c => reflectCorner p₀ c ∈ S

/-- The inner cells with a corner in a set. -/
def cellsOf (S : Finset (Fin (m + 8) × ZMod 4)) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun c =>
    ¬IsOuterCell c ∧ ∃ s : Path × ZMod 4, cornerCell s.1 s.2 = c ∧ (newPoint s.1, s.2) ∈ S

/-- The part at the new extra point. -/
theorem mem_joinRegion_extra (j : ZMod 4) :
    (oldPoint p₀, j) ∈ joinRegion p₀ S₀ T ↔
      cornerCell (topCorner j).1 (topCorner j).2 ∈ T := by
  simp [joinRegion, oldPoint]

/-- The part at an old crossing. -/
theorem mem_joinRegion_old {p : Fin m} (hp : p ≠ p₀) (j : ZMod 4) :
    (oldPoint p, j) ∈ joinRegion p₀ S₀ T ↔ (p, -j) ∈ S₀ := by
  simp [joinRegion, oldPoint, hp]

/-- The part in the piece. -/
theorem mem_joinRegion_new (q : Path) (j : ZMod 4) :
    (newPoint q, j) ∈ joinRegion p₀ S₀ T ↔ cornerCell q j ∈ T := by
  simp [joinRegion, newPoint]

/-- The labels at the new extra point. -/
theorem pointLabels_joinRegion :
    pointLabels (oldPoint p₀) (joinRegion p₀ S₀ T) = topLabels T := by
  ext j
  simp [pointLabels, topLabels, mem_joinRegion_extra]

/-- The images of old corners in a joined set. -/
theorem mem_joinRegion_reflectCorner (hl : sideLabels T = pointLabels p₀ S₀)
    (c : Fin m × ZMod 4) : reflectCorner p₀ c ∈ joinRegion p₀ S₀ T ↔ c ∈ S₀ := by
  obtain ⟨p, k⟩ := c
  by_cases hp : p = p₀
  · subst hp
    rw [reflectCorner_point, mem_joinRegion_new]
    simpa [sideLabels, pointLabels] using Finset.ext_iff.1 hl k
  · rw [reflectCorner_old hp, mem_joinRegion_old hp, neg_neg]

/-- A cell on the right has the label of its row. -/
theorem cornerCell_endOfSide : ∀ c : Fin 4 × Fin 4, ¬IsOuterCell c → c.2 = 3 →
    cornerCell (sideCorner (endOfSide c.1)).1 (sideCorner (endOfSide c.1)).2 = c := by
  decide +kernel

/-- A cell at the top has one label. -/
theorem cornerCell_topCorner_next : ∀ (q : Path) (j i : ZMod 4),
    pathEdge q j = Sum.inr (Sum.inl i) →
      cornerCell (topCorner (i - 1)).1 (topCorner (i - 1)).2 = cornerCell q j ∨
        IsOuterCell (cornerCell (topCorner (i - 1)).1 (topCorner (i - 1)).2) ∧
          IsOuterCell (cornerCell q j) := by
  decide +kernel

/-- The images of old ends in a joined set. -/
theorem mem_joinRegion_reflectEnd (hT : ∀ c ∈ T, ¬IsOuterCell c)
    (hl : sideLabels T = pointLabels p₀ S₀) (h₀ : (p₀, 0) ∉ S₀) (t : Fin m × ZMod 4) :
    reflectEnd p₀ t ∈ joinRegion p₀ S₀ T ↔ (t.1, t.2 - 1) ∈ S₀ := by
  obtain ⟨p, k⟩ := t
  by_cases hp : p = p₀
  · subst hp
    rw [reflectEnd_point, mem_joinRegion_new, ← mem_joinRegion_reflectCorner hl,
      reflectCorner_point, mem_joinRegion_new]
    rcases cornerCell_side (sideTarget k).1 (sideTarget k).2 k
        ((pathEdge_side (sideTarget k).1 (sideTarget k).2 k).2 rfl) with
      ⟨rfl, ho⟩ | ⟨-, ho, h3, he⟩
    · refine iff_of_false (fun h => hT _ h ho) fun h => hT _ h ?_
      exact (cornerCell_sideCorner _).1.2 (sub_self 1)
    · rw [← he, cornerCell_endOfSide _ ho h3]
  · rw [reflectEnd_old hp, mem_joinRegion_old hp, neg_sub]

/-- **A union of old faces with the cells of its labels is a union of faces.** -/
theorem isFaceUnion_joinRegion (h : IsLoopCode p₀ edge₀ low₀ P₀)
    (hS₀ : IsFaceUnion edge₀ P₀ S₀) (hT : ∀ c ∈ T, ¬IsOuterCell c)
    (hl : sideLabels T = pointLabels p₀ S₀) :
    IsFaceUnion (edge p₀ edge₀) (marked p₀ P₀) (joinRegion p₀ S₀ T) := by
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · rcases end_cases (p₀ := p₀) d with
      ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
    · rw [faceNext_extra, mem_joinRegion_new, mem_joinRegion_extra]
    · rw [faceNext, edge_inner hq, mem_joinRegion_new, mem_joinRegion_new]
      rcases cornerCell_next q j t hq with e | ⟨e, e'⟩
      · rw [e]
      · exact iff_of_false (fun h => hT _ h e) fun h => hT _ h e'
    · rw [faceNext_top hq, mem_joinRegion_extra, mem_joinRegion_new]
      rcases cornerCell_topCorner_next q j i hq with e | ⟨e, e'⟩
      · rw [e]
      · exact iff_of_false (fun h => hT _ h e) fun h => hT _ h e'
    · rw [faceNext_reflectEnd, mem_joinRegion_reflectCorner hl,
        mem_joinRegion_reflectEnd hT hl (fun e => hS₀.2 _ e h.base_mem), ← hS₀.1 (edge₀ t),
        faceNext, h.edge_edge]
  · obtain ⟨z, j⟩ := d
    rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · by_cases hp : p = p₀
      · subst hp
        rw [mem_joinRegion_extra] at hd
        rw [mem_marked_extra, ← (cornerCell_topCorner j).1]
        exact hT _ hd
      · rw [mem_joinRegion_old hp] at hd
        rw [mem_marked_old hp]
        exact hS₀.2 _ hd
    · rw [mem_joinRegion_new] at hd
      rw [mem_marked_new]
      rintro (ho | ⟨h3, hP⟩)
      · exact hT _ hd ho
      · refine hS₀.2 _ ((mem_joinRegion_reflectCorner hl _).1 ?_) hP
        rwa [reflectCorner_point, mem_joinRegion_new, cornerCell_endOfSide _ (hT _ hd) h3]

/-- The corners of one inner cell follow one another inside the piece or at its sides. -/
theorem same_cell : ∀ s s' : Path × ZMod 4, ¬IsOuterCell (cornerCell s.1 s.2) →
    cornerCell s.1 s.2 = cornerCell s'.1 s'.2 →
      s' = s ∨ pieceNext s = some s' ∨ pieceNext s' = some s ∨
        (pieceNext s).bind pieceNext = some s' := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- A set closed under passing to the next corner contains whole cells. -/
theorem mem_iff_cornerCell_mem_cellsOf (hS : IsFaceUnion (edge p₀ edge₀) (marked p₀ P₀) S)
    (s : Path × ZMod 4) :
    (newPoint s.1, s.2) ∈ S ↔ cornerCell s.1 s.2 ∈ cellsOf S := by
  have hnext : ∀ a b, pieceNext a = some b →
      ((newPoint b.1, b.2) ∈ S ↔ (newPoint a.1, a.2) ∈ S) := fun a b e => by
    rw [← hS.1 (newPoint a.1, a.2), faceNext_inner e]
  simp only [cellsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ⟨fun ho => hS.2 _ h ((mem_marked_new _ _).2 (Or.inl ho)), s, rfl, h⟩, ?_⟩
  rintro ⟨ho, s', e, h⟩
  rcases same_cell s s' ho e.symm with rfl | e' | e' | e'
  · exact h
  · exact (hnext _ _ e').1 h
  · exact (hnext _ _ e').2 h
  · obtain ⟨u, hu, hu'⟩ := Option.bind_eq_some_iff.1 e'
    exact (hnext _ _ hu).1 ((hnext _ _ hu').1 h)

/-- The cells of a set lie inside. -/
theorem not_isOuterCell_of_mem_cellsOf {c : Fin 4 × Fin 4} (hc : c ∈ cellsOf S) :
    ¬IsOuterCell c :=
  (Finset.mem_filter.1 hc).2.1

/-- The cells on the right of a set are those of the labels of its old part. -/
theorem sideLabels_cellsOf (hS : IsFaceUnion (edge p₀ edge₀) (marked p₀ P₀) S) :
    sideLabels (cellsOf S) = pointLabels p₀ (oldHalf p₀ S) := by
  ext i
  simp [sideLabels, pointLabels, oldHalf, reflectCorner_point, mem_iff_cornerCell_mem_cellsOf hS]

/-- **A union of faces is joined from its parts.** -/
theorem joinRegion_parts (hS : IsFaceUnion (edge p₀ edge₀) (marked p₀ P₀) S) :
    joinRegion p₀ (oldHalf p₀ S) (cellsOf S) = S := by
  ext ⟨z, j⟩
  rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · by_cases hp : p = p₀
    · subst hp
      rw [mem_joinRegion_extra, ← mem_iff_cornerCell_mem_cellsOf hS, ← hS.1 (oldPoint p, j),
        faceNext_extra]
    · simp [mem_joinRegion_old hp, oldHalf, reflectCorner_old hp]
  · rw [mem_joinRegion_new, mem_iff_cornerCell_mem_cellsOf hS (q, j)]

/-- The old part of a union of faces is one. -/
theorem isFaceUnion_oldHalf (h : IsLoopCode p₀ edge₀ low₀ P₀)
    (hS : IsFaceUnion (edge p₀ edge₀) (marked p₀ P₀) S) :
    IsFaceUnion edge₀ P₀ (oldHalf p₀ S) := by
  have hmem : ∀ c, c ∈ oldHalf p₀ S ↔ reflectCorner p₀ c ∈ S := fun c => by simp [oldHalf]
  have hoff : ∀ c ∈ oldHalf p₀ S, c ∉ P₀ := fun c hc hP =>
    hS.2 _ ((hmem c).1 hc) ((mem_marked_reflectCorner h.base_mem c).2 hP)
  refine ⟨fun d => ?_, hoff⟩
  have e : reflectEnd p₀ (edge₀ d) ∈ S ↔ faceNext edge₀ d ∈ oldHalf p₀ S := by
    conv_lhs => rw [← joinRegion_parts hS]
    exact mem_joinRegion_reflectEnd (fun c hc => not_isOuterCell_of_mem_cellsOf hc)
      (sideLabels_cellsOf hS) (fun e => hoff _ e h.base_mem) _
  rw [← e, ← hS.1 (reflectEnd p₀ (edge₀ d)), faceNext_reflectEnd, h.edge_edge, hmem]

/-- The parts of a joined set. -/
theorem oldHalf_joinRegion (hl : sideLabels T = pointLabels p₀ S₀) :
    oldHalf p₀ (joinRegion p₀ S₀ T) = S₀ := by
  ext c
  simp [oldHalf, mem_joinRegion_reflectCorner hl]

/-- Every cell has a corner. -/
theorem exists_corner : ∀ c : Fin 4 × Fin 4, ¬IsOuterCell c →
    ∃ s : Path × ZMod 4, cornerCell s.1 s.2 = c := by
  decide +kernel

/-- The cells of a joined set. -/
theorem cellsOf_joinRegion (hT : ∀ c ∈ T, ¬IsOuterCell c) :
    cellsOf (joinRegion p₀ S₀ T) = T := by
  ext c
  simp only [cellsOf, Finset.mem_filter, Finset.mem_univ, true_and, mem_joinRegion_new]
  refine ⟨fun ⟨_, s, e, h⟩ => e ▸ h, fun h => ⟨hT c h, ?_⟩⟩
  obtain ⟨s, e⟩ := exists_corner c (hT c h)
  exact ⟨s, e, e ▸ h⟩

end FloerTheory.DiagonalPiece
