import Canon.Lemmas.FurtherNotions.PlaneDrawing.Words
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The square grid is a plane map

The grid has the vertices `ℕ × ℕ`, and every vertex is joined to its right and to its upper
neighbour. Its darts, listed anticlockwise around every vertex, form a plane map
(`FurtherNotions.hasPlaneWords_grid`): a flow through the grid is the difference of its partial sums
along the columns of squares.
-/

namespace FurtherNotions

open Function

/-- The darts of the grid. The dart `((p, c), e)` belongs to the edge that joins the vertex `p` to
its right neighbour (`c = false`) or to its upper neighbour (`c = true`); it is the end of this edge
at `p` (`e = false`) or at the neighbour (`e = true`). -/
abbrev GridDart : Type := ((ℕ × ℕ) × Bool) × Bool

/-- The other dart of the edge of a dart of the grid. -/
def gridFlip (d : GridDart) : GridDart := (d.1, !d.2)

/-- The vertex of the grid at which a dart lies. -/
def gridBase : GridDart → ℕ × ℕ
  | ((p, _), false) => p
  | ((p, false), true) => (p.1 + 1, p.2)
  | ((p, true), true) => (p.1, p.2 + 1)

/-- The other dart of the other dart of an edge is the dart itself. -/
theorem involutive_gridFlip : Involutive gridFlip := fun d => by simp [gridFlip]

/-- The dart to the left neighbour of a vertex of the grid, if there is one. -/
def gridLeft : ℕ → ℕ → List GridDart
  | 0, _ => []
  | i + 1, j => [(((i, j), false), true)]

/-- The dart to the lower neighbour of a vertex of the grid, if there is one. -/
def gridDown : ℕ → ℕ → List GridDart
  | _, 0 => []
  | i, j + 1 => [(((i, j), true), true)]

/-- The darts at a vertex of the grid, anticlockwise, starting with the dart to the right. -/
def gridWord (v : ℕ × ℕ) : List GridDart :=
  ((v, false), false) :: ((v, true), false) :: (gridLeft v.1 v.2 ++ gridDown v.1 v.2)

/-- The word at a vertex of the grid lists exactly the darts at this vertex. -/
theorem mem_gridWord (v : ℕ × ℕ) (d : GridDart) : d ∈ gridWord v ↔ gridBase d = v := by
  obtain ⟨i, j⟩ := v
  obtain ⟨⟨⟨a, b⟩, c⟩, e⟩ := d
  cases i <;> cases j <;> cases c <;> cases e <;>
    simp [gridWord, gridLeft, gridDown, gridBase, eq_comm]

/-- The word at a vertex of the grid lists no dart twice. -/
theorem nodup_gridWord (v : ℕ × ℕ) : (gridWord v).Nodup := by
  obtain ⟨i, j⟩ := v
  cases i <;> cases j <;> simp [gridWord, gridLeft, gridDown]

/-- The flow through the edges to the right of the lower `j` vertices of the column `i`. -/
def gridColumn (z : GridDart → ℚ) (i j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range j, z (((i, k), false), false)

/-- One more vertex of a column adds the flow through the edge to its right. -/
theorem gridColumn_succ (z : GridDart → ℚ) (i j : ℕ) :
    gridColumn z i (j + 1) = gridColumn z i j + z (((i, j), false), false) :=
  Finset.sum_range_succ _ _

/-- The sums along two neighbouring columns of a flow differ by the flow through the edge between
them. -/
theorem gridColumn_eq {z : GridDart → ℚ} (hz : ∀ d, z (gridFlip d) = -z d)
    (hv : ∀ v, ((gridWord v).map z).sum = 0) (i j : ℕ) :
    gridColumn z i (j + 1) = gridColumn z (i + 1) (j + 1) + z (((i + 1, j), true), false) := by
  have h1 : ∀ a b c, z (((a, b), c), true) = -z (((a, b), c), false) := fun a b c =>
    hz (((a, b), c), false)
  induction j with
  | zero =>
    have h2 := hv (i + 1, 0)
    simp only [gridWord, gridLeft, gridDown, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, h1] at h2
    rw [gridColumn_succ, gridColumn_succ]
    simp only [gridColumn, Finset.range_zero, Finset.sum_empty]
    linarith
  | succ j ih =>
    have h2 := hv (i + 1, j + 1)
    simp only [gridWord, gridLeft, gridDown, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, h1] at h2
    rw [gridColumn_succ, gridColumn_succ z (i + 1)]
    linarith

/-- The value of the corner in front of a dart of the grid. -/
def gridCorner (z : GridDart → ℚ) : GridDart → ℚ
  | (((i, j), false), false) => gridColumn z i j
  | (((i, j), false), true) => gridColumn z i (j + 1)
  | (((i, j), true), false) => gridColumn z i (j + 1)
  | (((i, j), true), true) => gridColumn z i (j + 1) + z (((i, j), true), false)

/-- **The grid is a plane map.** -/
theorem hasPlaneWords_grid : HasPlaneWords gridFlip (fun _ => True) gridBase := by
  refine ⟨gridWord, nodup_gridWord, fun v d => by rw [mem_gridWord, true_and], fun z hz hv =>
    ⟨gridCorner z, fun d _ => ?_, fun v => ⟨gridColumn z v.1 v.2, ?_⟩⟩⟩
  · have h1 : ∀ a b c, z (((a, b), c), true) = -z (((a, b), c), false) := fun a b c =>
      hz (((a, b), c), false)
    obtain ⟨⟨⟨i, j⟩, c⟩, e⟩ := d
    cases c <;> cases e <;> simp only [gridFlip, gridCorner, Bool.not_false, Bool.not_true, h1]
    · exact gridColumn_succ z i j
    · rw [gridColumn_succ]
      ring
    · ring
  · have h1 : ∀ a b c, z (((a, b), c), true) = -z (((a, b), c), false) := fun a b c =>
      hz (((a, b), c), false)
    have h2 := hv v
    obtain ⟨i, j⟩ := v
    have h3 := gridColumn_succ z i j
    cases i with
    | zero =>
      cases j with
      | zero => exact ⟨rfl, h3, trivial⟩
      | succ j =>
        simp only [gridWord, gridLeft, gridDown, List.nil_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, h1] at h2
        refine ⟨rfl, h3, ?_, trivial⟩
        simp only [gridCorner]
        linarith
    | succ i =>
      have h4 := gridColumn_eq hz hv i j
      cases j with
      | zero =>
        refine ⟨rfl, h3, ?_, trivial⟩
        simp only [gridCorner]
        linarith
      | succ j =>
        simp only [gridWord, gridLeft, gridDown, List.cons_append, List.nil_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, h1] at h2
        refine ⟨rfl, h3, ?_, ?_, trivial⟩ <;> simp only [gridCorner, h1] <;> linarith

end FurtherNotions
