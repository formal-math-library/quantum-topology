/-
Adding a column of `n` cells to an alcove label.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveRegular
import Canon.Lemmas.KazhdanWenzl.AlcoveWall

/-!
# Adding a column to an alcove label

An alcove diagram with a column of `n` cells put in front of it is an alcove diagram: each of
the `n` rows becomes one cell longer. In the Verlinde category of `SL_n` this is the tensor
product with the determinant, which is the unit object; the contents of all cells that can be
added go up by one.

* `KazhdanWenzl.Alc.addCol`: the alcove label with a column added; `mem_addCol`,
  `rowLen_addCol`.
* `KazhdanWenzl.Alc.addCol_edge`, `KazhdanWenzl.Alc.newCell_addCol`,
  `KazhdanWenzl.Alc.content_newCell_addCol`: a step between two labels gives a step between the
  labels with a column added, whose cell is the cell of the step moved one column to the right.
* `KazhdanWenzl.Alc.addContents_addCol`: the contents of the cells in the first `n` rows that
  can be added go up by one.
* `KazhdanWenzl.Alc.mem_addCol_of_level_zero`, `KazhdanWenzl.Alc.pathStd_box_of_forall_snd`: the
  empty label with a column added is the column with `n` cells, and the tableau of a path to a
  column has the entry `j + 1` in the row of index `j`.
* `KazhdanWenzl.Alc.exists_addCol_eq`: a label whose `n`-th row is not empty is a label with a
  column added.
-/

namespace YoungDiagram

variable {n K : ℕ} {μ : YoungDiagram}

/-- An alcove diagram with a cell added to each of its `n` rows is an alcove diagram. -/
theorem IsAlcove.addColumn (h : IsAlcove n K μ) : IsAlcove n K (addColumn n μ) := by
  refine ⟨(colLen_zero_addColumn h.1).le, ?_⟩
  rw [rowLen_addColumn, rowLen_addColumn]
  have := h.2
  split_ifs <;> omega

namespace Std

/-- A standard tableau all of whose cells lie in the first column has the entry `j + 1` in the
row of index `j`. -/
theorem box_eq_of_forall_snd {m : ℕ} (T : Std m) (h : ∀ j, (T.box j).2 = 0) (j : Fin m) :
    T.box j = (j.val, 0) := by
  have key : ∀ (k : ℕ) (j : Fin m), j.val = k → T.box j = (j.val, 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk
      have h1 := T.isStdSeq.fst_le j
      rcases h1.lt_or_eq with h2 | h2
      · have h3 := ih (T.box j).1 (by omega) ⟨(T.box j).1, by have := j.isLt; omega⟩ rfl
        have h4 : T.box ⟨(T.box j).1, by have := j.isLt; omega⟩ = T.box j :=
          h3.trans (Prod.ext rfl (h j).symm)
        have h5 := congrArg Fin.val (T.isStdSeq.1 h4)
        simp only at h5
        omega
      · exact Prod.ext h2 (h j)
  exact key _ j rfl

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram

/-- The contents of the cells in the first `n` rows that can be added to a diagram with a cell
added to each of these rows are the contents for the diagram, plus one. -/
theorem addContents_addColumn (n : ℕ) (μ : YoungDiagram) :
    addContents n (addColumn n μ) = (addContents n μ).image (· + 1) := by
  ext c
  rw [Finset.mem_image, mem_addContents]
  constructor
  · rintro ⟨i, hi, h0, rfl⟩
    refine ⟨(μ.rowLen i : ℤ) - i, mem_addContents.2 ⟨i, hi, ?_, rfl⟩, ?_⟩
    · rcases h0 with h0 | h0
      · exact Or.inl h0
      · rw [rowLen_addColumn, rowLen_addColumn, if_pos hi, if_pos (by omega)] at h0
        exact Or.inr (by omega)
    · rw [rowLen_addColumn, if_pos hi]
      push_cast
      ring
  · rintro ⟨c₀, hc₀, rfl⟩
    obtain ⟨i, hi, h0, rfl⟩ := mem_addContents.1 hc₀
    refine ⟨i, hi, ?_, ?_⟩
    · rcases h0 with h0 | h0
      · exact Or.inl h0
      · rw [rowLen_addColumn, rowLen_addColumn, if_pos hi, if_pos (by omega)]
        exact Or.inr (by omega)
    · rw [rowLen_addColumn, if_pos hi]
      push_cast
      ring

end ContentRep

end HeckeAlgebraB

namespace KazhdanWenzl

namespace Alc

open YoungDiagram HeckeAlgebraB.ContentRep

variable {n l : ℕ}

/-- The alcove label with a column of `n` cells put in front of the diagram: each of the `n`
rows becomes one cell longer. -/
def addCol {m : ℕ} (μ : Alc n l m) : Alc n l (n + m) :=
  ofIsAlcove μ.isAlcove.addColumn (by rw [card_addColumn, μ.1.2.1, Nat.add_comm])

theorem addCol_val {m : ℕ} (μ : Alc n l m) : (addCol μ).1.1 = addColumn n μ.1.1 :=
  rfl

/-- The cells of the label with a column added: the cells of the first column in the first `n`
rows, and the cells of the diagram moved one column to the right. -/
theorem mem_addCol {m : ℕ} (μ : Alc n l m) {x : ℕ × ℕ} :
    x ∈ (addCol μ).1.1 ↔ x.1 < n ∧ (x.2 = 0 ∨ (x.1, x.2 - 1) ∈ μ.1.1) :=
  mem_addColumn_iff_of_colLen_zero_le μ.1.2.2

/-- The rows of the label with a column added. -/
theorem rowLen_addCol {m : ℕ} (μ : Alc n l m) (i : ℕ) :
    (addCol μ).1.1.rowLen i = μ.1.1.rowLen i + if i < n then 1 else 0 :=
  rowLen_addColumn n μ.1.1 i

/-- A step between two labels gives a step between the labels with a column added. -/
theorem addCol_edge {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : edge n l m μ ν) :
    edge n l (n + m) (addCol μ) (addCol ν) := by
  intro x hx
  rw [mem_addCol] at hx ⊢
  exact ⟨hx.1, hx.2.imp id fun hm => h hm⟩

/-- The cell of the step between the labels with a column added is the cell of the step moved
one column to the right. -/
theorem newCell_addCol {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : edge n l m μ ν) :
    newCell (covBy_of_edge (addCol_edge h)) =
      ((newCell (covBy_of_edge h)).1, (newCell (covBy_of_edge h)).2 + 1) := by
  have e : ((newCell (covBy_of_edge h)).1, (newCell (covBy_of_edge h)).2 + 1 - 1) =
      newCell (covBy_of_edge h) := Prod.ext rfl (Nat.add_sub_cancel _ _)
  refine (eq_newCell (covBy_of_edge (addCol_edge h)) ?_ ?_).symm
  · rw [mem_addCol]
    refine ⟨ν.fst_lt (x := newCell (covBy_of_edge h)) (newCell_mem _), Or.inr ?_⟩
    change ((newCell (covBy_of_edge h)).1, (newCell (covBy_of_edge h)).2 + 1 - 1) ∈ ν.1.1
    rw [e]
    exact newCell_mem _
  · rw [mem_addCol]
    rintro ⟨-, h1 | h1⟩
    · exact Nat.succ_ne_zero _ h1
    · change ((newCell (covBy_of_edge h)).1, (newCell (covBy_of_edge h)).2 + 1 - 1) ∈ μ.1.1 at h1
      rw [e] at h1
      exact newCell_notMem (covBy_of_edge h) h1

/-- The content of the cell of the step between the labels with a column added is the content
of the cell of the step, plus one. -/
theorem content_newCell_addCol {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)}
    (h : edge n l m μ ν) :
    ((newCell (covBy_of_edge (addCol_edge h))).2 : ℤ) -
        (newCell (covBy_of_edge (addCol_edge h))).1 =
      ((newCell (covBy_of_edge h)).2 : ℤ) - (newCell (covBy_of_edge h)).1 + 1 := by
  rw [newCell_addCol h]
  push_cast
  ring

/-- The contents of the cells in the first `n` rows that can be added to the label with a
column added are the contents for the label, plus one. -/
theorem addContents_addCol {m : ℕ} (μ : Alc n l m) :
    addContents n (addCol μ).1.1 = (addContents n μ.1.1).image (· + 1) :=
  addContents_addColumn n μ.1.1

/-- The empty label with a column added is the column with `n` cells. -/
theorem mem_addCol_of_level_zero (μ : Alc n l 0) {x : ℕ × ℕ} :
    x ∈ (addCol μ).1.1 ↔ x.1 < n ∧ x.2 = 0 := by
  rw [mem_addCol, eq_bot_of_card_eq_zero μ.1.2.1]
  simp [notMem_bot]

/-- The tableau of a path to a label whose cells lie in the first column has the entry `j + 1`
in the row of index `j`. -/
theorem pathStd_box_of_forall_snd {m : ℕ} {μ : Alc n l m} (hμ : ∀ x ∈ μ.1.1, x.2 = 0)
    (s : PieriPath (edge n l) m μ) (j : Fin m) : (pathStd n l s).box j = (j.val, 0) :=
  (pathStd n l s).box_eq_of_forall_snd
    (fun i => hμ _ (shape_pathStd n l s ▸ Std.mem_shape.2 ⟨i, rfl⟩)) j

/-- A label whose `n`-th row is not empty is a label with a column added. -/
theorem exists_addCol_eq (hn : 1 ≤ n) {m : ℕ} (μ : Alc n l m) (h : 0 < μ.1.1.rowLen (n - 1)) :
    ∃ (m' : ℕ) (κ : Alc n l m'), m = n + m' ∧ (addCol κ).1.1 = μ.1.1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m', κ, hm, hκ, -⟩ := YDn.exists_addColumn_eq μ.1 h
  rw [YDn.val_addColumn] at hκ
  have h0 := rowLen_addColumn n κ.1 0
  have h1 := rowLen_addColumn n κ.1 (n - 1)
  rw [hκ, if_pos (by omega)] at h0 h1
  have h2 := μ.2
  exact ⟨m', ⟨κ, by omega⟩, by omega, hκ⟩

end Alc

end KazhdanWenzl
