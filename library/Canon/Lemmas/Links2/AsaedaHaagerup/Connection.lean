import Canon.Lemmas.Links2.AsaedaHaagerup.FourGraphs
import Canon.Published2.AsaedaHaagerup.Connection

/-!
# Biunitarity of the connection of the Asaeda–Haagerup subfactor

The values of the connection satisfy the orthogonality relations.

## Main results

* `Published2.AsaedaHaagerup.isBiunitary_connection`: the connection is biunitary.
-/

open Published2.Paragroup

namespace Published2.AsaedaHaagerup

/-- The pairs of paths down and right with the same ends that start at an even vertex of the first
graph: their common ends and their corners. -/
def evenRows : List (Fin 15 × Fin 12 × Fin 12 × Fin 12) :=
  [(0, 0, 1, 1), (0, 2, 1, 1), (2, 0, 1, 1), (2, 2, 1, 1), (2, 2, 1, 3), (2, 2, 3, 1),
    (2, 2, 3, 3), (2, 4, 3, 3), (4, 2, 3, 3), (4, 4, 3, 3), (4, 4, 3, 5), (4, 4, 5, 3),
    (4, 4, 5, 5), (4, 6, 5, 5), (4, 10, 5, 5), (6, 4, 5, 5), (6, 6, 5, 5), (6, 6, 5, 11),
    (6, 6, 11, 5), (6, 6, 11, 11), (6, 10, 5, 5), (8, 6, 7, 7), (8, 8, 7, 7), (10, 8, 9, 9),
    (11, 4, 5, 5), (11, 6, 5, 5), (11, 6, 5, 7), (11, 6, 7, 5), (11, 6, 7, 7), (11, 8, 7, 7),
    (11, 10, 5, 5), (13, 6, 7, 7), (13, 8, 7, 7), (14, 6, 11, 11), (14, 8, 9, 9)]

/-- The pairs of paths down and right with the same ends that start at an odd vertex of the first
graph: their common ends and their corners. -/
def oddRows : List (Fin 15 × Fin 12 × Fin 12 × Fin 12) :=
  [(1, 1, 0, 0), (1, 1, 0, 2), (1, 1, 2, 0), (1, 1, 2, 2), (1, 3, 2, 2), (3, 1, 2, 2),
    (3, 3, 2, 2), (3, 3, 2, 4), (3, 3, 4, 2), (3, 3, 4, 4), (3, 5, 4, 4), (5, 3, 4, 4),
    (5, 5, 4, 4), (5, 5, 4, 6), (5, 5, 4, 10), (5, 5, 6, 4), (5, 5, 6, 6), (5, 5, 6, 10),
    (5, 5, 10, 4), (5, 5, 10, 6), (5, 5, 10, 10), (5, 7, 6, 6), (5, 11, 6, 6), (7, 5, 6, 6),
    (7, 7, 6, 6), (7, 11, 6, 6), (9, 7, 8, 8), (9, 9, 8, 8), (12, 5, 6, 6), (12, 7, 6, 6),
    (12, 7, 6, 8), (12, 7, 8, 6), (12, 7, 8, 8), (12, 9, 8, 8), (12, 11, 6, 6)]

/-- The values of the connection. -/
theorem cells : (cellValue 0 1 1 0 = 1 ∧ cellValue 0 1 1 2 = 1 ∧ cellValue 2 1 1 0 = 1 ∧
      cellValue 2 3 3 4 = 1 ∧ cellValue 4 3 3 2 = 1 ∧ cellValue 4 5 5 10 = 1 ∧
      cellValue 4 5 5 6 = 1 ∧ cellValue 11 5 5 4 = 1 ∧ cellValue 11 12 7 8 = 1) ∧
    (cellValue 13 12 7 6 = 1 ∧ cellValue 13 12 7 8 = 1 ∧ cellValue 14 12 11 6 = 1 ∧
      cellValue 14 12 9 8 = 1 ∧ cellValue 6 5 5 4 = 1 ∧ cellValue 6 5 5 10 = 1 ∧
      cellValue 8 7 7 6 = 1 ∧ cellValue 8 9 7 8 = 1 ∧ cellValue 10 9 9 8 = 1) ∧
    (cellValue 11 5 5 10 = -1 ∧ cellValue 2 1 1 2 = -1 / (beta ^ 2 - 1) ∧
      cellValue 2 3 3 2 = 1 / (beta ^ 2 - 1) ∧
      cellValue 2 1 3 2 = beta * √(beta ^ 2 - 2) / (beta ^ 2 - 1) ∧
      cellValue 2 3 1 2 = beta * √(beta ^ 2 - 2) / (beta ^ 2 - 1)) ∧
    (cellValue 4 3 3 4 = -1 / (2 * beta ^ 2 - 1) ∧ cellValue 4 5 5 4 = 1 / (2 * beta ^ 2 - 1) ∧
      cellValue 4 3 5 4 = 2 * beta * √(beta ^ 2 - 1) / (2 * beta ^ 2 - 1) ∧
      cellValue 4 5 3 4 = 2 * beta * √(beta ^ 2 - 1) / (2 * beta ^ 2 - 1)) ∧
    (cellValue 11 5 5 6 = 1 / (beta ^ 2 - 2) ∧ cellValue 11 12 7 6 = -1 / (beta ^ 2 - 2) ∧
      cellValue 11 5 7 6 = √(beta ^ 2 + 1) / (beta ^ 2 - 2) ∧
      cellValue 11 12 5 6 = √(beta ^ 2 + 1) / (beta ^ 2 - 2)) ∧
    (cellValue 6 5 5 6 = -√(beta ^ 2 - 2) / √(2 * beta ^ 2 - 1) ∧
      cellValue 6 7 11 6 = √(beta ^ 2 - 2) / √(2 * beta ^ 2 - 1) ∧
      cellValue 6 5 11 6 = √(beta ^ 2 + 1) / √(2 * beta ^ 2 - 1) ∧
      cellValue 6 7 5 6 = √(beta ^ 2 + 1) / √(2 * beta ^ 2 - 1)) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The rows of the values of the connection are orthonormal. -/
theorem rows : ∀ q ∈ evenRows,
    ∑ b, (PointedGraph.asaedaHaagerup.adj q.1 b * Fintype.card (fourGraphs.Edge b q.2.1) : ℝ) *
      (cellValue q.1 b q.2.2.1 q.2.1 * cellValue q.1 b q.2.2.2 q.2.1) =
      if q.2.2.1 = q.2.2.2 then 1 else 0 := by
  obtain ⟨h, -, -⟩ := beta_facts
  obtain ⟨hv, hr, ht, hg, -⟩ := sqrt_facts
  obtain ⟨h0, h1, h2, h3, h5, -, -⟩ := ne_facts
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩,
    ⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, ⟨e1, e2, e3, e4⟩, f1, f2, f3, f4⟩ := cells
  simp only [evenRows, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, PointedGraph.asaedaHaagerup_adj_eq_table, card_edge]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_succ, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      c1, c2, c3, c4, c5, d1, d2, d3, d4, e1, e2, e3, e4, f1, f2, f3, f4]
  all_goals
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 c1 c2 c3 c4 c5 d1 d2 d3 d4 e1 e2 e3
      e4 f1 f2 f3 f4
    grind

/-- The rows of the mirrored values are orthonormal with the weights. -/
theorem cols : ∀ q ∈ oddRows,
    ∑ b, (PointedGraph.asaedaHaagerup.adj q.1 b * Fintype.card (fourGraphs.Edge b q.2.1) : ℝ) *
      (weight (.inl b) * (cellValue b q.1 q.2.1 q.2.2.1 * cellValue b q.1 q.2.1 q.2.2.2)) =
      if q.2.2.1 = q.2.2.2 then weight (.inl q.1) * weight (.inr q.2.1) / weight (.inr q.2.2.1)
      else 0 := by
  obtain ⟨h, -, -⟩ := beta_facts
  obtain ⟨hv, hr, ht, hg, hvg⟩ := sqrt_facts
  obtain ⟨h0, h1, h2, h3, h5, h6, h7⟩ := ne_facts
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩,
    ⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, ⟨e1, e2, e3, e4⟩, f1, f2, f3, f4⟩ := cells
  simp only [oddRows, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, PointedGraph.asaedaHaagerup_adj_eq_table, card_edge]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_succ, weight, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, c1, c2, c3, c4, c5, d1, d2, d3, d4, e1, e2, e3, e4, f1, f2, f3, f4]
  all_goals
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 c1 c2 c3 c4 c5 d1 d2 d3 d4 e1 e2 e3
      e4 f1 f2 f3 f4
    grind

/-- The connection of the Asaeda–Haagerup subfactor is biunitary. -/
theorem isBiunitary_connection : connection.IsBiunitary := by
  have hlow (c d) : fourGraphs.lower.adj c d = PointedGraph.asaedaHaagerupDual.adj c d := rfl
  refine FourGraphs.isBiunitary_renormalized isSimple_fourGraphs (fun a b c d => cellValue a b c d)
    (fun a d => ?_) (fun a d c c' ha h h' => ?_) fun a d c c' ha h h' => ?_
  · have hup (c d) : fourGraphs.upper.adj c d = PointedGraph.asaedaHaagerup.adj c d := rfl
    simp only [hlow, hup, card_edge]
    revert a d
    decide
  · have hq : (a, d, c, c') ∈ evenRows := by
      simp only [side_eq, hlow, card_edge, PointedGraph.asaedaHaagerupDual_adj_eq_table] at ha h h'
      revert a d c c'
      decide +kernel
    have key := congrArg Complex.ofReal (rows _ hq)
    push_cast [apply_ite Complex.ofReal] at key
    simp only [Complex.conj_ofReal]
    exact key
  · have hq : (a, d, c, c') ∈ oddRows := by
      simp only [side_eq, hlow, card_edge, PointedGraph.asaedaHaagerupDual_adj_eq_table] at ha h h'
      revert a d c c'
      decide +kernel
    have key := congrArg Complex.ofReal (cols _ hq)
    push_cast [apply_ite Complex.ofReal] at key
    simp only [Complex.conj_ofReal]
    exact key

end Published2.AsaedaHaagerup
