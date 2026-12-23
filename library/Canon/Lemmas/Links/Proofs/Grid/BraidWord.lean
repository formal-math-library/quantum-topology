import Canon.Lemmas.Grid.BraidWordExponent
import Canon.Lemmas.Grid.EventBraidWord
import Canon.Lemmas.Grid.Transpose
import Canon.Lemmas.Links3.Grid.BraidRow

/-!
# The braid word of a grid diagram, by rows and by columns

A planar grid diagram gives a closed braid around a cylinder in two ways: the top side of the grid
is glued to the bottom side, or the right side to the left side. The word
`Published3.Grid.braidWord G` is that of the first braid and lists the crossings row by row. The
word `Grid.Diagram.braidWord G` is that of the second braid and lists the crossings column by
column. Reflecting the grid in its diagonal exchanges the two constructions.

## Main results

* `Published.Links.GridBraid.braidWord_eq`: the second word of a grid diagram is the first word of
  the transposed diagram, with the same number of strands.
* `Published.Links.GridBraid.braidStrands_ne_numStrands`: for the same grid diagram the two braids
  can have different numbers of strands.
-/

namespace Published.Links.GridBraid

open Finset Published3.Grid _root_.Grid.Events

variable {n : ℕ} (G : _root_.Grid.Diagram n)

/-- The vertical arcs of the transposed diagram that pass through the row `i` belong to the rows of
the diagram that are met just before the column `i`, without the row of the `X` of this column. -/
theorem columnsThrough_transpose (i : Fin n) :
    columnsThrough G.transpose i = (G.rowsBefore i).erase (G.X i) := by
  ext j
  have h : G.O.symm j ≠ G.X.symm j := G.transpose.O_ne_X j
  have hj : j = G.X i ↔ G.X.symm j = i := G.X.symm_apply_eq.symm
  simp only [columnsThrough, _root_.Grid.Diagram.rowsBefore, mem_filter, mem_erase,
    mem_univ, true_and, ne_eq, hj]
  change _root_.Grid.InOpenArc (G.O.symm j) (G.X.symm j) i ↔ _
  simp only [_root_.Grid.InOpenArc, Fin.ext_iff, Fin.lt_def, ne_eq] at h ⊢
  omega

/-- The two braids have the same number of strands. -/
theorem braidStrands_eq : G.braidStrands = numStrands G.transpose := by
  refine congrArg card (filter_congr fun j _ => ?_)
  change _ ↔ G.X.symm j < G.O.symm j
  rw [Fin.lt_def]
  omega

/-- The letters of the row `i` of the transposed diagram are those of the column `i` of the
diagram. -/
theorem map_row_transpose (i : Fin n) :
    ((if G.X i < G.O i then List.finRange n else (List.finRange n).reverse).filterMap
      (crossing G.transpose i)).map (fun a => (a.1.val, a.2)) = G.columnLetters i := by
  have hX : G.X i ∉ columnsThrough G.transpose i := X_symm_notMem_columnsThrough G.transpose i
  have hO : G.O i ∉ columnsThrough G.transpose i := O_symm_notMem_columnsThrough G.transpose i
  have hp : #{j ∈ G.rowsBefore i | j < G.X i} = rank (columnsThrough G.transpose i) (G.X i) := by
    rw [rank, columnsThrough_transpose, filter_erase, erase_eq_of_notMem (by simp)]
  have hq : #{j ∈ (G.rowsBefore i).erase (G.X i) | j < G.O i} =
      rank (columnsThrough G.transpose i) (G.O i) := by
    rw [rank, columnsThrough_transpose]
  have hs (s : Bool) (l : List ℕ) : l.filterMap (fun k => some (k, s)) = l.map fun k => (k, s) :=
    congrFun List.filterMap_eq_map l
  rw [← G.letters_sym_rowsBefore, List.map_filterMap]
  simp only [sym, letters, hp, hq]
  rcases lt_or_gt_of_ne (G.O_ne_X i) with h | h
  · have h1 (c : Fin n) : (G.X i < c ∧ c < G.O i ∨ G.O i < c ∧ c < G.X i) ↔
        G.O i < c ∧ c < G.X i := or_iff_right fun h' => (h'.1.trans h'.2).not_gt h
    have h2 := rank_mono (columnsThrough G.transpose i) h.le
    rw [if_neg h.not_gt, List.filterMap_reverse, filterMap_finRange_eq_filterMap_range' hO
      (fun k => some (k, true)) _ fun c => (map_crossing G.transpose i c).trans (if_congr
        (and_congr_right' (h1 c)) (congrArg (fun s => some (_, s)) (decide_eq_true h)) rfl), hs]
    split_ifs with h3
    · simp [h2.antisymm h3]
    · rw [List.map_reverse]
  · have h1 (c : Fin n) : (G.X i < c ∧ c < G.O i ∨ G.O i < c ∧ c < G.X i) ↔
        G.X i < c ∧ c < G.O i := or_iff_left fun h' => (h'.1.trans h'.2).not_gt h
    rw [if_pos h, if_pos (rank_mono _ h.le), filterMap_finRange_eq_filterMap_range' hX
      (fun k => some (k, false)) _ fun c => (map_crossing G.transpose i c).trans (if_congr
        (and_congr_right' (h1 c)) (congrArg (fun s => some (_, s)) (decide_eq_false h.not_gt))
          rfl), hs]

/-- **The two braid words of a grid diagram agree up to transposition**: the number of strands and
the word `Grid.Diagram.braidWord`, which is read column by column, are the number of strands and the
word `Published3.Grid.braidWord`, which is read row by row, of the diagram reflected in the
diagonal. -/
theorem braidWord_eq :
    (⟨G.braidStrands, G.braidWord⟩ : (m : ℕ) × List (Fin (m - 1) × Bool)) =
      ⟨numStrands G.transpose, braidWord G.transpose⟩ := by
  have key {m m' : ℕ} (h : m = m') (l : List (Fin (m - 1) × Bool)) (l' : List (Fin (m' - 1) × Bool))
      (hl : l.map (fun a => (a.1.val, a.2)) = l'.map (fun a => (a.1.val, a.2))) :
      (⟨m, l⟩ : (m : ℕ) × List (Fin (m - 1) × Bool)) = ⟨m', l'⟩ := by
    subst h
    refine congrArg _ (List.map_injective_iff.2 (fun a b hab => ?_) hl)
    simpa [Prod.ext_iff, Fin.ext_iff] using hab
  refine key (braidStrands_eq G) _ _ ?_
  rw [braidWord, List.map_flatMap]
  refine Eq.trans ?_ (List.flatMap_congr fun i _ => (map_row_transpose G i).symm)
  change _ = G.braidLetters
  rw [_root_.Grid.Diagram.braidWord, List.map_filterMap]
  refine (List.filterMap_congr fun a ha => ?_).trans List.filterMap_some
  rw [dif_pos (G.lt_of_mem_braidLetters ha)]
  rfl

/-- For the same grid diagram the braids that are read row by row and column by column can differ,
even in the number of strands: for a diagram of the left-handed trefoil the first has two strands
and the second has three. -/
theorem braidStrands_ne_numStrands :
    numStrands (⟨1, finRotate 5 ^ 2, by decide⟩ : _root_.Grid.Diagram 5) = 2 ∧
      (⟨1, finRotate 5 ^ 2, by decide⟩ : _root_.Grid.Diagram 5).braidStrands = 3 := by
  decide

end Published.Links.GridBraid
