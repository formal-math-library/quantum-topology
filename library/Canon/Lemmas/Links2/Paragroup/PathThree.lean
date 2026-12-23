import Canon.PlanarAlgebra.GraphPlanarAlgebra

/-!
# The path with three vertices

An example for the tests of essential paths.
-/

open BipartiteMultigraph

namespace Published2.Paragroup.PathThree

/-- The path with the vertices `0`, `1` and `2`. -/
def path : BipartiteMultigraph (Fin 3) where
  adj := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]
  adj_comm := by decide
  side := ![false, true, false]
  side_ne := by decide

/-- An edge of the path is determined by its ends. -/
theorem dart_eq {d e : path.Dart} (h : d.src = e.src) (h' : d.dst = e.dst) : d = e := by
  obtain ⟨v, w, i⟩ := d
  obtain ⟨v', w', j⟩ := e
  obtain rfl : v = v' := h
  obtain rfl : w = w' := h'
  have h1 : path.adj v w ≤ 1 := (by decide : ∀ v w, path.adj v w ≤ 1) v w
  rw [show i = j from Fin.ext (by omega)]

/-- The ends of an edge. -/
theorem dst_eq_one {d : path.Dart} (h : d.src ≠ 1) : d.dst = 1 := by
  have := d.index.pos
  revert h this
  exact (by decide : ∀ v w, v ≠ 1 → 0 < path.adj v w → w = 1) d.src d.dst

/-- A sum over the edges between two vertices of the path. -/
theorem sum_edge {v w : Fin 3} (f : Fin (path.adj v w) → ℂ) :
    ∑ i, f i = if h : 0 < path.adj v w then f ⟨0, h⟩ else 0 := by
  have h1 : path.adj v w ≤ 1 := (by decide : ∀ v w, path.adj v w ≤ 1) v w
  split_ifs with h
  · refine Finset.sum_eq_single _ (fun i _ hi => absurd (Fin.ext ?_) hi) fun h' =>
      absurd (Finset.mem_univ _) h'
    change i.val = 0
    omega
  · exact Finset.sum_eq_zero fun i _ => absurd i.pos h

/-- The step from the end of the path. -/
def step : path.Dart := ⟨0, 1, ⟨0, by decide⟩⟩

/-- The combination `√(μ 2) (1 → 0 → 1) - √(μ 0) (1 → 2 → 1)` of two detours. -/
noncomputable def detours (μ : Fin 3 → ℝ) : List path.Dart → ℂ
  | [d, e] => if d.src = 1 ∧ e.src = d.dst ∧ e.dst = 1 then
      if d.dst = 0 then (√(μ 2) : ℂ) else -√(μ 0) else 0
  | _ => 0

end Published2.Paragroup.PathThree
