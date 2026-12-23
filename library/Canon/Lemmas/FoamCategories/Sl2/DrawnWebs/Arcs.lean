/-
The arcs in which the heights of one column of bricks change.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Columns

/-!
# Arcs along the bricks

In the strip between the heights `-2` and `0` a column of bricks between two uprights is divided by
a bar, which goes down from the left to the right. With a part of each of the two uprights it is an
arc.

* `FoamCat.Sl2.upright`, `FoamCat.Sl2.bar`: the uprights and the bars.
* `FoamCat.Sl2.isArc_bar_upright`, `FoamCat.Sl2.isArc_upright_bar_upright`: the arcs.
-/

open Set Jordan Skein.WebDrawing

namespace FoamCat.Sl2

/-- The vertical segment between two heights. -/
def upright (x u v : ℝ) : Set ℂ := {z | z.re = x ∧ z.im ∈ uIcc u v}

/-- The bar of the column that begins at `x`. -/
def bar (x : ℝ) : Set ℂ := {z | z.im ∈ Icc (-3 / 2) (-1 / 2) ∧ z.re = x - 1 / 2 - z.im}

variable {x u v : ℝ}

/-- A vertical segment is an arc. -/
theorem isArc_upright (x : ℝ) (h : u ≠ v) : IsArc (upright x u v) ⟨x, u⟩ ⟨x, v⟩ := by
  wlog huv : u < v generalizing u v
  · rw [upright, uIcc_comm]
    exact (this h.symm (h.lt_or_gt.resolve_left huv)).symm
  have := isArc_graph (f := fun _ => x) continuousOn_const huv
  rwa [show graph (fun _ => x) u v = upright x u v from
    ext fun z => by rw [upright, uIcc_of_le huv.le]; exact and_comm] at this

/-- A bar is an arc. -/
theorem isArc_bar (x : ℝ) : IsArc (bar x) ⟨x, -1 / 2⟩ ⟨x + 1, -3 / 2⟩ := by
  have := (isArc_graph (f := fun y => x - 1 / 2 - y) (u := -3 / 2) (v := -1 / 2) (by fun_prop)
    (by norm_num)).symm
  rwa [show x - 1 / 2 - -1 / 2 = x by ring, show x - 1 / 2 - -3 / 2 = x + 1 by ring] at this

/-- A bar meets the upright on its right in its lower end. -/
theorem bar_inter_upright (x v : ℝ) : bar x ∩ upright (x + 1) (-3 / 2) v = {⟨x + 1, -3 / 2⟩} := by
  ext z
  constructor
  · rintro ⟨⟨-, h₁⟩, h₂, -⟩
    exact Complex.ext h₂ (by simp only; linarith)
  · rintro rfl
    exact ⟨⟨⟨le_rfl, by norm_num⟩, by ring⟩, rfl, left_mem_uIcc⟩

/-- A bar with a part of the upright on its right is an arc. -/
theorem isArc_bar_upright (x : ℝ) (hv : v ≠ -3 / 2) :
    IsArc (bar x ∪ upright (x + 1) (-3 / 2) v) ⟨x, -1 / 2⟩ ⟨x + 1, v⟩ :=
  (isArc_bar x).union (isArc_upright _ hv.symm) (bar_inter_upright x v)

/-- A bar with parts of the uprights on its two sides is an arc. -/
theorem isArc_upright_bar_upright (x : ℝ) (hu : u ≠ -1 / 2) (hv : v ≠ -3 / 2) :
    IsArc (upright x u (-1 / 2) ∪ (bar x ∪ upright (x + 1) (-3 / 2) v)) ⟨x, u⟩ ⟨x + 1, v⟩ := by
  refine (isArc_upright x hu).union (isArc_bar_upright x hv) ?_
  ext z
  constructor
  · rintro ⟨⟨h₁, -⟩, ⟨-, h₂⟩ | ⟨h₂, -⟩⟩
    · exact Complex.ext h₁ (by simp only; linarith)
    · linarith
  · rintro rfl
    exact ⟨⟨rfl, right_mem_uIcc⟩, .inl ⟨⟨by norm_num, le_rfl⟩, by ring⟩⟩

end FoamCat.Sl2
