import Canon.Lemmas.LowDimensionalTopology.Drawing.RankGrid
import Canon.Lemmas.Grid.PictureCode
import Canon.Published3.Grid.Crossing

/-!
# Crossings of a grid diagram: two versions that agree

The proofs about pictures of grid diagrams follow the knot and list the corners `(a q, b q)`,
`(a q, b (q + 1))` of its picture, for two periodic sequences `a` and `b` of real numbers.  There
the `q`-th vertical segment crosses the `p`-th horizontal one when each of them runs between the
ends of the other.

## Main results

* `Published3.Links.GridCrossing.crosses_corner_iff`: for the corners of the picture of a grid
  diagram these are the official crossings.
* `Published3.Links.GridCrossing.exists_crosses_iff`: the crossings of any two sequences of corners
  are those of a grid diagram.
-/

open Grid.RoundStair

namespace Published3.Links.GridCrossing

variable {n : ℕ}

/-- Whether two segments cross depends only on the order of the coordinates of the corners. -/
theorem crosses_congr {a b a' b' : ℤ → ℝ} (ha : ∀ q q', a q < a q' ↔ a' q < a' q')
    (hb : ∀ q q', b q < b q' ↔ b' q < b' q') (q p : ℤ) : Crosses a b q p ↔ Crosses a' b' q p := by
  simp only [Crosses, Strictly, ha, hb]

/-- For the corners of the picture of a grid diagram, met from the column `i` on, the two versions
of a crossing agree. -/
theorem crosses_corner_iff (G : Grid.Diagram n) (i : Fin n) (q p : ℤ) :
    Crosses (G.cornerX i) (G.cornerY i) q p ↔
      Published3.Grid.IsCrossing G ((G.next ^ q) i) (G.O ((G.next ^ p) i)) := by
  have hX : (G.next ^ (p + 1)) i = G.X.symm (G.O ((G.next ^ p) i)) := by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    rfl
  have hX' : G.X ((G.next ^ (q + 1)) i) = G.O ((G.next ^ q) i) := by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    exact G.X.apply_symm_apply _
  simp only [Crosses, Strictly, Grid.Diagram.cornerX, Grid.Diagram.cornerY, Nat.cast_lt,
    Fin.val_fin_lt, Published3.Grid.IsCrossing, Set.uIoo_eq_union, hX, hX', Set.mem_union,
    Set.mem_Ioo, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  tauto

/-- The crossings of any two periodic sequences of corners are the official crossings of a grid
diagram. -/
theorem exists_crosses_iff (hn : 0 < n) {K : ℝ} {a b : ℤ → ℝ} (h : IsCorners n K a b) :
    ∃ (G : Grid.Diagram n) (i : Fin n), ∀ q p, Crosses a b q p ↔
      Published3.Grid.IsCrossing G ((G.next ^ q) i) (G.O ((G.next ^ p) i)) := by
  have hn' : n ≠ 1 := by
    rintro rfl
    have h1 := (h.step_fst 0).1
    have h2 := h.periodic_fst 0
    rw [Nat.cast_one] at h2
    rw [h2, sub_self, abs_zero] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨G, i, -, hG⟩ := LowDimensionalTopology.exists_grid_of_corners (by omega) h.periodic_fst
    h.periodic_snd (fun q q' e => h.sep_fst q q' (by simp [e])) fun q q' e =>
      h.sep_snd q q' (by simp [e])
  refine ⟨G, i, fun q p => (crosses_congr (fun q q' => ?_) (fun q q' => ?_) q p).trans
    (crosses_corner_iff G i q p)⟩
  · rw [← (hG q q').1, LowDimensionalTopology.gridColumns, LowDimensionalTopology.gridColumns, add_lt_add_iff_left]
  · rw [← (hG q q').2, LowDimensionalTopology.gridRows, LowDimensionalTopology.gridRows, add_lt_add_iff_left]

end Published3.Links.GridCrossing
