import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Canon.Lemmas.PrincipalGraph.PerronVectors
import Canon.Published2.Haagerup.Index
import Canon.Published2.Haagerup.Pair
import Canon.Published2.PrincipalGraphPair.Perron

/-!
# The 4-partite graph of the Haagerup pair

## Main results

* `Published2.Haagerup.upperWeight_eq`, `Published2.Haagerup.lowerWeight_eq`: the dimensions of the
  vertices.
* `Published2.Haagerup.card_edge`: the vertical edges.
* `Published2.Haagerup.index_facts`, `Published2.Haagerup.sqrt_facts`: the index and square roots
  that occur in the connection.
-/

open Published2.PointedGraph Published2.Paragroup

namespace Published2.Haagerup

/-- The depths of the vertices of the principal graph. -/
theorem isLevel_haagerup : IsLevel PointedGraph.haagerup ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] :=
  ⟨rfl, by decide, by decide⟩

/-- The dimensions of the even and odd vertices of the principal graph. -/
theorem upperWeight_eq : pair.perronFourGraphs.upperWeight = ![1, √index, index - 1,
    √index * (index - 2), index - 1, √index, 1, index - 1, √index, 1] :=
  perronVector_eq pair.isConnected_principal PointedGraph.haagerupPerron_pos rfl
    PointedGraph.haagerup_adj_perron

/-- The dimensions of the even and odd vertices of the dual principal graph. -/
theorem lowerWeight_eq : pair.perronFourGraphs.lowerWeight = ![1, √index, index - 1,
    √index * (index - 2), index, index - 2, √index, √index] :=
  perronVector_eq pair.isConnected_dualPrincipal PointedGraph.haagerupDualPerron_pos rfl
    PointedGraph.haagerupDual_adj_perron

/-- The number of vertical edges. -/
theorem card_edge (v : Fin 10) (w : Fin 8) : Fintype.card (pair.perronFourGraphs.Edge v w) =
    ![![0, 1, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 1, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0, 0, 0, 1],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0]] v w := by
  refine (pair.card_edge_fourGraphs _ v w).trans ?_
  revert v w
  decide

/-- The sides of the vertices of the principal graph. -/
theorem side_eq (v : Fin 10) : pair.perronFourGraphs.upper.side v =
    ![false, true, false, true, false, true, false, false, true, false] v := by
  have h := isLevel_haagerup.mem_oddVertices v
  have h1 : pair.perronFourGraphs.upper.side v = true ↔ v ∈ oddVertices PointedGraph.haagerup :=
    @decide_eq_true_iff _ (Classical.propDecidable _)
  rw [Bool.eq_iff_iff, h1, h]
  clear h h1
  revert v
  decide

/-- The 4-partite graph has no multiple edges. -/
theorem isSimple_perronFourGraphs : pair.perronFourGraphs.IsSimple where
  upper a b := by revert a b; exact (by decide : ∀ a b, PointedGraph.haagerup.adj a b ≤ 1)
  lower a b := by revert a b; exact (by decide : ∀ a b, PointedGraph.haagerupDual.adj a b ≤ 1)
  vertical a c := by rw [card_edge]; revert a c; decide

/-- Facts on the index. -/
theorem index_facts : index ^ 2 = 5 * index - 3 ∧ 4 < index ∧ index < 5 := by
  have h1 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h2 : 3 < √13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : √13 < 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold index
  exact ⟨by linear_combination h1 / 4, by linarith, by linarith⟩

/-- The square roots in the phases of the connection. -/
theorem sqrt_facts : (√(index - 4) : ℂ) ^ 2 = index - 4 ∧ (√(8 - index) : ℂ) ^ 2 = 8 - index ∧
    (√(index - 1) : ℂ) ^ 2 = index - 1 ∧ (√(5 - index) : ℂ) ^ 2 = 5 - index ∧
    (√(index - 4) : ℂ) * √(index - 1) = 1 ∧ (√(8 - index) : ℂ) * √(5 - index) = 2 * index - 7 := by
  obtain ⟨h, h4, h5⟩ := index_facts
  have key (x : ℝ) (hx : 0 ≤ x) : (√x : ℂ) ^ 2 = x := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using key (index - 4) (by linarith)
  · simpa using key (8 - index) (by linarith)
  · simpa using key (index - 1) (by linarith)
  · simpa using key (5 - index) (by linarith)
  · rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith),
      show (index - 4) * (index - 1) = 1 by linear_combination h, Real.sqrt_one, Complex.ofReal_one]
  · rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith),
      show (8 - index) * (5 - index) = (2 * index - 7) ^ 2 by linear_combination -3 * h,
      Real.sqrt_sq (by linarith)]
    push_cast
    rfl

end Published2.Haagerup
