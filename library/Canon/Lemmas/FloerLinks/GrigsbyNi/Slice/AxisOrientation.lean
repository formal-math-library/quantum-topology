/-
Lemmas only: the gradings of the grid with the axis in the two directions of the axis.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisSlice
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.RectangleComponent
import Canon.Lemmas.Grid.ComponentSign
import Canon.Lemmas.Grid.TotalAlexander

/-!
# The two directions of the axis

The grid with the axis has the same decorated cells in both directions of the axis.  With `c` the
number of points of a state inside the rectangle, the Alexander grading of the axis is
`c - n / 2 - 1` in one direction and `n / 2 - c` in the other, and the gradings of the other
components are the same, so the total gradings differ by `2 c - (n + 1)`.

## Main results

* `FloerLinks.GrigsbyNi.alexander_axisComponent`
* `FloerLinks.GrigsbyNi.markCells_axisDiagram`
* `FloerLinks.GrigsbyNi.totalAlexander_axisDiagram_false`
-/

open Finset Grid Grid.BraidGrid Equiv

namespace FloerLinks.GrigsbyNi

section Swapped

variable {N : ℕ} {G G' : Diagram N}

/-- A component keeps its grading when the decorations of other columns are exchanged. -/
theorem alexander_eq_of_swapped
    (hmark : ∀ i, (G'.X i = G.X i ∧ G'.O i = G.O i) ∨ (G'.X i = G.O i ∧ G'.O i = G.X i))
    {c : G.Component} {c' : G'.Component} (hcol : G'.columns c' = G.columns c)
    (hX : ∀ i ∈ G.columns c, G'.X i = G.X i) (hO : ∀ i ∈ G.columns c, G'.O i = G.O i)
    (x : Perm (Fin N)) : G'.alexander x c' = G.alexander x c := by
  have eX : markPoints G'.X (G'.columns c') = markPoints G.X (G.columns c) := by
    rw [hcol, markPoints, markPoints]
    exact image_congr fun i hi => by simp only [hX i hi]
  have eO : markPoints G'.O (G'.columns c') = markPoints G.O (G.columns c) := by
    rw [hcol, markPoints, markPoints]
    exact image_congr fun i hi => by simp only [hO i hi]
  have key : ∀ (σ : Perm (Fin N)) (s : Finset (Fin N)),
      symPairCount (markPoints G'.X univ) (markPoints σ s) +
        symPairCount (markPoints G'.O univ) (markPoints σ s) =
      symPairCount (markPoints G.X univ) (markPoints σ s) +
        symPairCount (markPoints G.O univ) (markPoints σ s) := fun σ s => by
    simp only [symPairCount, pairCount_markPoints_markPoints, sum_comm (s := s),
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases hmark i with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    ring
  have hn : G'.numO c' = G.numO c := congrArg Finset.card hcol
  rw [Diagram.alexander, Diagram.alexander, eX, eO, hn]
  congr 1
  have := key G.X (G.columns c)
  have := key G.O (G.columns c)
  linarith

/-- Diagrams with the same succession of columns have the same components. -/
def componentEquiv (h : G'.next = G.next) : G.Component ≃ G'.Component :=
  Quotient.congr (Equiv.refl _) fun a b => by
    show G.next.SameCycle a b ↔ G'.next.SameCycle a b
    rw [h]

/-- The components correspond column by column. -/
theorem componentEquiv_comp (h : G'.next = G.next) (i : Fin N) :
    componentEquiv h (G.comp i) = G'.comp i := rfl

/-- Corresponding components have the same columns. -/
theorem columns_componentEquiv (h : G'.next = G.next) (c : G.Component) :
    G'.columns (componentEquiv h c) = G.columns c := by
  ext i
  rw [G'.mem_columns, G.mem_columns, ← componentEquiv_comp h, (componentEquiv h).apply_eq_iff_eq]

end Swapped

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hnm : n ≤ m)
  (r : Fin w.length → Bool)

/-- Every column is an old one or one of the axis. -/
theorem exists_axisCol_or_axisSideCol (i : Fin (size w + 2)) :
    (∃ j, i = axisCol w (n := n) j) ∨ ∃ u, i = axisSideCol w hnm u := by
  obtain ⟨j | u, rfl⟩ := (bijective_axisCol w hnm).2 i
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨u, rfl⟩

/-- The two directions have the same decorations up to exchange. -/
theorem swapped_axisDiagram (e e' : Bool) (i : Fin (size w + 2)) :
    ((axisDiagram w hnm r e').X i = (axisDiagram w hnm r e).X i ∧
      (axisDiagram w hnm r e').O i = (axisDiagram w hnm r e).O i) ∨
    ((axisDiagram w hnm r e').X i = (axisDiagram w hnm r e).O i ∧
      (axisDiagram w hnm r e').O i = (axisDiagram w hnm r e).X i) := by
  rcases exists_axisCol_or_axisSideCol w hnm i with ⟨j, rfl⟩ | ⟨u, rfl⟩
  · simp [axisDiagram_X, axisDiagram_O]
  · simp only [axisDiagram_X_side, axisDiagram_O_side]
    cases e <;> cases e' <;> simp

/-- The two directions have the same decorated cells. -/
theorem markCells_axisDiagram (e e' : Bool) :
    (axisDiagram w hnm r e').markCells = (axisDiagram w hnm r e).markCells := by
  ext ⟨i, j⟩
  rcases swapped_axisDiagram w hnm r e e' i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [Diagram.markCells, h1, h2, or_comm]

/-- The two directions have the same succession of columns. -/
theorem next_axisDiagram (e e' : Bool) :
    (axisDiagram w hnm r e').next = (axisDiagram w hnm r e).next := by
  refine Equiv.ext fun i => ?_
  rcases exists_axisCol_or_axisSideCol w hnm i with ⟨j, rfl⟩ | ⟨u, rfl⟩
  · rw [axisDiagram_next, axisDiagram_next]
  · rw [axisDiagram_next_side, axisDiagram_next_side]

/-- The decorations inside the rectangle are the `X`s of the cut left ends. -/
theorem rectMarks_axis (e : Bool) :
    rectMarks (axisSideCol w hnm false) (axisSideCol w hnm true) (axisSideRow w (n := n) false)
        (axisSideRow w (n := n) true) (axisDiagram w hnm r e).X = n ∧
      rectMarks (axisSideCol w hnm false) (axisSideCol w hnm true) (axisSideRow w (n := n) false)
        (axisSideRow w (n := n) true) (axisDiagram w hnm r e).O = 0 := by
  have hle := cut_le_size w hnm
  have hval : ∀ j : Fin (size w),
      (axisSideCol w hnm false < axisCol w (n := n) j ∧
        axisCol w (n := n) j < axisSideCol w hnm true ↔ (j : ℕ) < n) ∧
      ∀ i : Fin (size w), (axisSideRow w (n := n) false < axisRow w (n := n) i ∧
        axisRow w (n := n) i < axisSideRow w (n := n) true ↔ size w - n ≤ (i : ℕ)) := fun j =>
    ⟨by simp only [axisSideCol, axisCol, Fin.lt_def, Bool.false_eq_true, if_false, if_true]
        constructor <;> intros <;> split_ifs at * <;> omega,
      fun i => by
        have := i.isLt
        simp only [axisSideRow, axisRow, Fin.lt_def, Bool.false_eq_true, if_false, if_true]
        constructor <;> intros <;> split_ifs at * <;> omega⟩
  have hside : ∀ u, ¬ (axisSideCol w hnm false < axisSideCol w hnm u ∧
      axisSideCol w hnm u < axisSideCol w hnm true) := fun u => by
    cases u <;> simp [axisSideCol, Fin.lt_def]
  constructor
  · refine Eq.trans ?_ (Fintype.card_fin n)
    symm
    refine card_bij (fun k _ => axisCol w (n := n) (colIdx w (.left (k.castLE hnm))))
      (fun k _ => ?_) (fun a _ b _ h => ?_) fun i hi => ?_
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [axisDiagram_X, diagram_X, ← and_assoc]
      refine ⟨((hval _).1).2 (by simp [colIdx_left_val]), ((hval (colIdx w (.left
        (k.castLE hnm)))).2 _).2 ?_⟩
      show size w - n ≤ (rowIdx w (.top (k.castLE hnm)) : ℕ)
      rw [rowIdx_top_val]
      simp only [Fin.val_castLE]
      omega
    · have h := (bijective_axisCol w hnm).1 (a₁ := Sum.inl _) (a₂ := Sum.inl _) h
      have h := congrArg Fin.val (Sum.inl.inj h)
      simp only [colIdx_left_val, Fin.val_castLE] at h
      exact Fin.ext h
    · obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hi
      rcases exists_axisCol_or_axisSideCol w hnm i with ⟨j, rfl⟩ | ⟨u, rfl⟩
      · obtain ⟨c, rfl⟩ := (colIdx w).surjective j
        obtain ⟨k, hk, rfl⟩ := (colIdx_lt_iff w hnm c).1 (((hval _).1).1 ⟨h1, h2⟩)
        exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
      · exact absurd ⟨h1, h2⟩ (hside u)
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hi => ?_)
    rcases exists_axisCol_or_axisSideCol w hnm i with ⟨j, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨c, rfl⟩ := (colIdx w).surjective j
      obtain ⟨k, hk, rfl⟩ := (colIdx_lt_iff w hnm c).1 (((hval _).1).1 ⟨hi.1, hi.2.1⟩)
      have h := ((hval (colIdx w (.left k))).2 _).1 ((axisDiagram_O w hnm r e _) ▸ hi.2.2)
      rw [diagram_O, rowIdx_ge_iff w hnm] at h
      obtain ⟨k', -, hk'⟩ := h
      exact nomatch hk'
    · exact hside u ⟨hi.1, hi.2.1⟩

/-- **The Alexander grading of the axis.** -/
theorem alexander_axisComponent (e : Bool) (x : Perm (Fin (size w + 2))) :
    (axisDiagram w hnm r e).alexander x (axisComponent w hnm r e) =
      if e then (n : ℚ) / 2 - axisCount w n x else (axisCount w n x : ℚ) - n / 2 - 1 := by
  have hle := cut_le_size w hnm
  have hab : axisSideCol w hnm false < axisSideCol w hnm true := by
    simp [axisSideCol, Fin.lt_def]
  have hpq : axisSideRow w (n := n) false < axisSideRow w (n := n) true := by
    simp [axisSideRow, Fin.lt_def]
  have hc := columns_axisComponent w hnm r e
  have hpoints : rectPoints (axisSideCol w hnm false) (axisSideCol w hnm true)
      (axisSideRow w (n := n) false) (axisSideRow w (n := n) true) x = axisCount w n x := by
    refine congrArg Finset.card (filter_congr fun i _ => ?_)
    have := (x i).isLt
    simp only [axisSideCol, axisSideRow, Fin.lt_def, Fin.le_def, Bool.false_eq_true, if_false,
      if_true]
    omega
  obtain ⟨hX, hO⟩ := rectMarks_axis w hnm r e
  cases e
  · rw [alexander_rectangle_rising hab hpq hc (axisDiagram_X_side w hnm r false false)
      (axisDiagram_X_side w hnm r false true) (axisDiagram_O_side w hnm r false false)
      (axisDiagram_O_side w hnm r false true), hpoints, hX, hO]
    simp
  · rw [alexander_rectangle_falling hab hpq hc (axisDiagram_X_side w hnm r true false)
      (axisDiagram_X_side w hnm r true true) (axisDiagram_O_side w hnm r true false)
      (axisDiagram_O_side w hnm r true true), hpoints, hX, hO]
    simp

/-- **The total gradings in the two directions.** -/
theorem totalAlexander_axisDiagram_false (x : Perm (Fin (size w + 2))) :
    (axisDiagram w hnm r false).totalAlexander x =
      (axisDiagram w hnm r true).totalAlexander x + (2 * axisCount w n x - (n + 1)) := by
  set G := axisDiagram w hnm r true
  set G' := axisDiagram w hnm r false
  have hnext : G'.next = G.next := next_axisDiagram w hnm r true false
  have hU : componentEquiv hnext (axisComponent w hnm r true) = axisComponent w hnm r false :=
    componentEquiv_comp hnext _
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  rw [Diagram.totalAlexander_cast, Diagram.totalAlexander_cast,
    ← (componentEquiv hnext).sum_comp (G'.alexander x)]
  have hdiff : ∀ c, G'.alexander x (componentEquiv hnext c) = G.alexander x c +
      if c = axisComponent w hnm r true then (2 * axisCount w n x - (n + 1) : ℚ) else 0 :=
    fun c => by
    split_ifs with hc
    · subst hc
      rw [hU, alexander_axisComponent, alexander_axisComponent, if_neg Bool.false_ne_true,
        if_pos rfl]
      ring
    · rw [add_zero]
      have hold : ∀ i ∈ G.columns c, ∃ j, i = axisCol w (n := n) j := fun i hi => by
        refine (exists_axisCol_or_axisSideCol w hnm i).resolve_right ?_
        rintro ⟨u, rfl⟩
        rw [G.mem_columns] at hi
        refine hc (hi ▸ G.mem_columns.1 ?_)
        rw [columns_axisComponent]
        cases u <;> simp
      refine alexander_eq_of_swapped (swapped_axisDiagram w hnm r true false)
        (columns_componentEquiv hnext c) (fun i hi => ?_) (fun i hi => ?_) x <;>
          obtain ⟨j, rfl⟩ := hold i hi
      · rw [axisDiagram_X, axisDiagram_X]
      · rw [axisDiagram_O, axisDiagram_O]
  simp only [hdiff, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

end FloerLinks.GrigsbyNi
