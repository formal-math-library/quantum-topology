/-
The letters of the braid word of a grid diagram: their positions and the exponent sum.
-/
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Braid.ExponentSum

/-!
# The exponent sum of the braid word of a grid diagram

The braid of a grid diagram (`Canon.Lemmas.Grid.BraidWord`) makes, in every column, the crossings
of the strand that jumps from the row of the `X` to the row of the `O` with the strands of the
rows in between.

## Main statements

* `Grid.Diagram.lt_of_mem_braidLetters`: every crossing is a crossing of two neighbouring
  strands: its position is smaller than the number of strands minus one, so no letter is dropped
  from the braid word.
* `Grid.Diagram.toAdd_exponentSum_braidWord`: the exponent sum of the braid word is the sum over
  the columns of the position of the jumping strand before the column minus its position after
  the column.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The rows of a set below a row `o`, for a row `x` of the set below `o`: the rows below `x`,
the row `x`, and the rows between `x` and `o`. -/
theorem card_filter_lt_eq_of_lt {R : Finset (Fin n)} {x o : Fin n} (hx : x ∈ R) (hxo : x < o) :
    (R.filter fun j => j < o).card =
      (R.filter fun j => j < x).card + 1 + (R.filter fun j => x < j ∧ j < o).card := by
  have h1 : ∑ j ∈ R, (if j = x then 1 else 0 : ℕ) = 1 := by
    rw [Finset.sum_ite_eq' R x, if_pos hx]
  have h2 : ∑ j ∈ R, ((if j < x then 1 else 0 : ℕ) + (if j = x then 1 else 0) +
      (if x < j ∧ j < o then 1 else 0)) = ∑ j ∈ R, (if j < o then 1 else 0 : ℕ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.lt_def, Fin.ext_iff] at hxo ⊢
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1] at h2
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  exact h2.symm

/-- The rows of a set below a row `x`, for a row `o` below `x` that is not in the set: the rows
below `o` and the rows between `o` and `x`. -/
theorem card_filter_lt_eq_of_gt {R : Finset (Fin n)} {x o : Fin n} (ho : o ∉ R) (hox : o < x) :
    (R.filter fun j => j < x).card =
      (R.filter fun j => j < o).card + (R.filter fun j => o < j ∧ j < x).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j ≠ o := fun h => ho (h ▸ hj)
  simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at hox hne ⊢
  split_ifs <;> omega

/-- The position after a column of the strand that has jumped to the row of the `O`: the number
of rows below it met before the column, without the row of the `X` if that is below. -/
theorem rankBefore_succ_O (G : Diagram n) (i : Fin n) :
    G.rankBefore (i + 1) (G.O i) =
      ((G.rowsBefore i).filter fun j => j < G.O i).card - if G.X i < G.O i then 1 else 0 := by
  unfold rankBefore
  rw [rowsBefore_succ, Finset.filter_insert, if_neg (lt_irrefl _), Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨G.X_mem_rowsBefore i, h⟩)]
  · have hnot : G.X i ∉ (G.rowsBefore i).filter (fun j => j < G.O i) :=
      fun hm => h (Finset.mem_filter.1 hm).2
    rw [Finset.erase_eq_of_notMem hnot]
    rfl

/-- Every crossing made in a column is a crossing of two neighbouring strands. -/
theorem lt_of_mem_columnLetters (G : Diagram n) (i : Fin n) {l : ℕ × Bool}
    (hl : l ∈ G.columnLetters i) : l.1 < G.braidStrands - 1 := by
  have hm := G.card_rowsBefore (c := i) i.isLt.le
  have hp := G.rankBefore_lt i.isLt.le (G.X_mem_rowsBefore i)
  unfold rankBefore at hp
  unfold columnLetters at hl
  split_ifs at hl with h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_range] at ha
    have h1 := card_filter_lt_eq_of_lt (G.X_mem_rowsBefore i) h
    have h2 := Finset.card_filter_le (G.rowsBefore i) (fun j => j < G.O i)
    simp only
    omega
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_range] at ha
    have hox : G.O i < G.X i := lt_of_le_of_ne (not_lt.1 h) (G.O_ne_X i)
    have h1 := card_filter_lt_eq_of_gt (G.O_notMem_rowsBefore i) hox
    simp only
    omega

/-- Every crossing of the braid of a grid diagram is a crossing of two neighbouring strands: the
position of every letter is smaller than the number of strands minus one. -/
theorem lt_of_mem_braidLetters (G : Diagram n) {l : ℕ × Bool} (hl : l ∈ G.braidLetters) :
    l.1 < G.braidStrands - 1 := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hl
  exact G.lt_of_mem_columnLetters i hi

/-- In a column, the number of crossings with the sign `true` minus the number of crossings with
the sign `false` is the position of the jumping strand before the column minus its position
after the column. -/
theorem countP_columnLetters (G : Diagram n) (i : Fin n) :
    (((G.columnLetters i).countP fun l => l.2 = true : ℕ) : ℤ) -
        ((G.columnLetters i).countP fun l => l.2 = false : ℕ) =
      (G.rankBefore i (G.X i) : ℤ) - G.rankBefore (i + 1) (G.O i) := by
  rw [rankBefore_succ_O]
  unfold columnLetters rankBefore
  split_ifs with h
  · have h1 := card_filter_lt_eq_of_lt (G.X_mem_rowsBefore i) h
    simp only [List.countP_map, Function.comp_def, Bool.false_eq_true, decide_false,
      List.countP_false, Function.const_apply, CharP.cast_eq_zero, decide_true, List.countP_true,
      List.length_range, zero_sub]
    omega
  · have hox : G.O i < G.X i := lt_of_le_of_ne (not_lt.1 h) (G.O_ne_X i)
    have h1 := card_filter_lt_eq_of_gt (G.O_notMem_rowsBefore i) hox
    simp only [List.countP_map, Function.comp_def, decide_true, List.countP_true,
      List.length_range, Bool.true_eq_false, decide_false, List.countP_false,
      Function.const_apply, CharP.cast_eq_zero, sub_zero, tsub_zero]
    omega

/-- The braid word has as many letters of each sign as the list of all crossings: no crossing is
dropped. -/
theorem countP_braidWord (G : Diagram n) (b : Bool) :
    (G.braidWord.countP fun x => x.2 = b) = G.braidLetters.countP fun l => l.2 = b := by
  have key : ∀ L : List (ℕ × Bool), (∀ l ∈ L, l.1 < G.braidStrands - 1) →
      ((L.filterMap fun l => if h : l.1 < G.braidStrands - 1 then
        some ((⟨l.1, h⟩ : Fin (G.braidStrands - 1)), l.2) else none).countP fun x => x.2 = b) =
        L.countP fun l => l.2 = b := by
    intro L hL
    induction L with
    | nil => rfl
    | cons l L ih =>
      have hl := hL l List.mem_cons_self
      rw [List.filterMap_cons, dif_pos hl, List.countP_cons, List.countP_cons,
        ih fun l' h' => hL l' (List.mem_cons_of_mem _ h')]
  exact key _ fun l hl => G.lt_of_mem_braidLetters hl

/-- The exponent sum of the braid word of a grid diagram is the sum over the columns of the
position of the strand in the row of the `X` before the column minus the position of the strand
in the row of the `O` after the column. -/
theorem toAdd_exponentSum_braidWord (G : Diagram n) :
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum G.braidStrands
      (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord))) =
      ∑ i : Fin n, ((G.rankBefore i (G.X i) : ℤ) - G.rankBefore (i + 1) (G.O i)) := by
  have key : ∀ cols : List (Fin n),
      (((cols.flatMap G.columnLetters).countP fun l => l.2 = true : ℕ) : ℤ) -
          ((cols.flatMap G.columnLetters).countP fun l => l.2 = false : ℕ) =
        (cols.map fun i : Fin n =>
          (G.rankBefore i (G.X i) : ℤ) - G.rankBefore (i + 1) (G.O i)).sum := by
    intro cols
    induction cols with
    | nil => simp
    | cons i cols ih =>
      rw [List.flatMap_cons, List.countP_append, List.countP_append, List.map_cons,
        List.sum_cons, ← ih, ← countP_columnLetters]
      push_cast
      ring
  rw [Braid.BraidGroup.toAdd_exponentSum_mk, countP_braidWord, countP_braidWord,
    Fin.sum_univ_def]
  exact key _

end Diagram

end Grid

