import Canon.Lemmas.Links3.Grid.BraidRow
import Canon.Lemmas.Links3.Proofs.Grid.Decorations
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Basic

/-!
# The braid of a grid diagram, twice

The official braid of a grid diagram runs upwards, and its strands are the vertical arcs.  In the
proofs about moves of closed braids the braid runs to the right, and its strands are the horizontal
arcs.  Flipping the diagram along its diagonal turns the second braid into the first one.

## Main results

* `Published3.Links.GridBraid.numStrands_eq`: the number of strands.
* `Published3.Links.GridBraid.closureWord_eq`: the braid word.
-/

namespace Published3.Links.GridBraid

open Canon.BraidWord Grid.Events Published3.Grid

variable {n : ℕ}

/-- The rows crossed by a line left of the column `t` are the strands of the transposed diagram that
pass through its row `t`, and the strand that turns there. -/
theorem activeRows_eq (G : Canon.GridDiagram n) (t : Fin n) :
    G.activeRows t = insert (G.X t) (columnsThrough (transpose (gridDiagram G)) t) := by
  ext r
  simp only [Canon.GridDiagram.activeRows, Canon.GridDiagram.IsActive, columnsThrough,
    inOpenArc_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [or_comm, Equiv.eq_symm_apply, eq_comm]
  rfl

/-- The strand that arrives in a column does not pass through it. -/
theorem X_notMem (G : Canon.GridDiagram n) (t : Fin n) :
    G.X t ∉ columnsThrough (transpose (gridDiagram G)) t :=
  X_symm_notMem_columnsThrough (transpose (gridDiagram G)) t

/-- The strand that leaves a column does not pass through it. -/
theorem O_notMem (G : Canon.GridDiagram n) (t : Fin n) :
    G.O t ∉ columnsThrough (transpose (gridDiagram G)) t :=
  O_symm_notMem_columnsThrough (transpose (gridDiagram G)) t

/-- **The number of strands** of the braid that runs to the right in a grid diagram is the official
number of strands of the transposed diagram. -/
theorem numStrands_eq (G : Canon.GridDiagram n) :
    G.numStrands = numStrands (transpose (gridDiagram G)) := by
  rw [Canon.GridDiagram.numStrands, activeRows_eq,
    Finset.card_insert_of_notMem (X_notMem G _), card_columnsThrough_add_one]

/-- The position of the strand that jumps in a column. -/
theorem jumpSource_eq (G : Canon.GridDiagram n) (t : Fin n) :
    G.jumpSource t = rank (columnsThrough (transpose (gridDiagram G)) t) (G.X t) := by
  rw [Canon.GridDiagram.jumpSource, activeRows_eq, Finset.filter_insert, if_neg (lt_irrefl _), rank]

/-- The position in which the strand that jumps in a column lands. -/
theorem jumpTarget_eq (G : Canon.GridDiagram n) (t : Fin n) :
    G.jumpTarget t = rank (columnsThrough (transpose (gridDiagram G)) t) (G.O t) := by
  rw [Canon.GridDiagram.jumpTarget, activeRows_eq, Finset.filter_insert, if_neg (by simp), rank]
  refine congrArg _ (Finset.filter_congr fun r hr => and_iff_right ?_)
  rintro rfl
  exact X_notMem G t hr

/-- The official crossings, with their positions and signs. -/
theorem crossing_eq (D : Grid.Diagram n) (t c : Fin n) : crossing D t c =
    if c ∈ columnsThrough D t ∧
        (D.X.symm t < c ∧ c < D.O.symm t ∨ D.O.symm t < c ∧ c < D.X.symm t) then
      letterAt (numStrands D) (rank (columnsThrough D t) c) (decide (D.O.symm t < D.X.symm t))
    else none := by
  unfold crossing
  split_ifs with h
  · exact (letterAt_of_lt _ _).symm
  · rfl

/-- The word of a jump downwards. -/
theorem jumpWord_of_le (m : ℕ) {i j : ℕ} (h : j ≤ i) :
    jumpWord m i j = ((List.range' j (i - j)).filterMap fun k => letterAt m k true).reverse := by
  rw [jumpWord, List.filterMap_reverse]
  split_ifs with h'
  · simp [h.antisymm h']
  · rfl

/-- The crossings in a column of a diagram are the official ones in the row of the transposed
diagram. -/
theorem jumpWord_eq (G : Canon.GridDiagram n) (t : Fin n) :
    jumpWord (numStrands (transpose (gridDiagram G))) (G.jumpSource t) (G.jumpTarget t) =
      (if G.X t < G.O t then List.finRange n else (List.finRange n).reverse).filterMap
        (crossing (transpose (gridDiagram G)) t) := by
  rw [jumpSource_eq, jumpTarget_eq]
  rcases lt_or_gt_of_ne (G.O_ne_X t) with h | h
  · rw [if_neg h.not_gt, List.filterMap_reverse, jumpWord_of_le _ (rank_mono _ h.le),
      filterMap_finRange_eq_filterMap_range' (O_notMem G t) _ _ fun c => ?_]
    have h1 (c : Fin n) : (G.X t < c ∧ c < G.O t ∨ G.O t < c ∧ c < G.X t) ↔
        G.O t < c ∧ c < G.X t := or_iff_right fun h' => (h'.1.trans h'.2).not_gt h
    exact (crossing_eq _ t c).trans (if_congr (and_congr_right' (h1 c))
      (congrArg _ (decide_eq_true h)) rfl)
  · rw [if_pos h, jumpWord, if_pos (rank_mono _ h.le),
      filterMap_finRange_eq_filterMap_range' (X_notMem G t) _ _ fun c => ?_]
    have h1 (c : Fin n) : (G.X t < c ∧ c < G.O t ∨ G.O t < c ∧ c < G.X t) ↔
        G.X t < c ∧ c < G.O t := or_iff_left fun h' => (h'.1.trans h'.2).not_gt h
    exact (crossing_eq _ t c).trans (if_congr (and_congr_right' (h1 c))
      (congrArg _ (decide_eq_false h.not_gt)) rfl)

/-- **The braid of a grid diagram.**  The braid word that is read from the columns of a grid
diagram, from left to right, is the official braid word of the transposed diagram, letter by
letter. -/
theorem closureWord_eq (G : Canon.GridDiagram n) :
    G.closureWord.map (fun l => (Fin.cast (by rw [numStrands_eq]) l.1, l.2)) =
      braidWord (transpose (gridDiagram G)) := by
  have key (m : ℕ) (h : G.numStrands = m) (w : List (ℕ × ℕ)) :
      (ofJumps G.numStrands w).map (fun l => (Fin.cast (by rw [h]) l.1, l.2)) = ofJumps m w := by
    subst h
    exact List.map_id _
  refine (key _ (numStrands_eq G) _).trans ?_
  rw [ofJumps, Canon.GridDiagram.jumps, List.ofFn_eq_map, List.flatMap_map, braidWord]
  exact congrArg (fun f => List.flatMap f _) (funext (jumpWord_eq G))

end Published3.Links.GridBraid
