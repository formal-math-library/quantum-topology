/-
The square of Izumi's pair of graphs and the official four graphs.
-/
import Canon.Lemmas.Links2.Proofs.SmallIndex.Izumi2221Graph
import Canon.Lemmas.Links2.Proofs.Subfactor.SquareNames
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleSquare
import Canon.Published2.Izumi2221.Pair
import Canon.Published2.PrincipalGraphPair.Perron

/-!
# The four graphs of Izumi's subfactor

The square `SmallIndexSubfactors.q2221Square` and the official four graphs of the pair `2221`, with
their Perron–Frobenius weights, agree once the vertices are named.

## Main definition

* `Published2.Links.Izumi2221.vertexName`: the names of the vertices of the graph `2221`.

## Main results

* `Published2.Links.Izumi2221.graphNorm_eq_q2221Modulus`: the norm of the graph.
* `Published2.Links.Izumi2221.izumi2221_adj_vertexName`: the edges of the graph.
* `Published2.Links.Izumi2221.areGraphsOf_q2221Square`: the four graphs and their weights.
* `Published2.Links.Izumi2221.q2221Graded_eq_depth`: the base vertices and the depths.
-/

namespace Published2.Links.Izumi2221

open SmallIndexSubfactors Published2.PointedGraph SquareNames

/-- The vertices of the graph `2221`, even ones first. -/
def vertexName : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun := Sum.elim ![0, 2, 4, 6] ![1, 3, 5, 7]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1, .inl 2, .inr 2, .inl 3, .inr 3]
  left_inv := by decide
  right_inv := by decide

theorem isLevel_izumi2221 : IsLevel PointedGraph.izumi2221 ![0, 1, 2, 3, 4, 3, 4, 3] :=
  ⟨rfl, by decide, by decide⟩

/-- **The norm of the graph `2221`** is the modulus. -/
theorem graphNorm_eq_q2221Modulus :
    PointedGraph.izumi2221.graphNorm = ENNReal.ofReal q2221Modulus := by
  rw [graphNorm_izumi2221, SmallIndexSubfactors.Izumi2221.β,
    SmallIndexSubfactors.Izumi2221.toReal_index, q2221Modulus]

/-- **The edges of the graph `2221`**: an even and an odd vertex are joined as `q2221Top` says. -/
theorem izumi2221_adj_vertexName (v v' : Fin 4 ⊕ Fin 4) :
    PointedGraph.izumi2221.adj (vertexName v) (vertexName v') =
      (GradedSquare.crossRel q2221Top (fun y x => q2221Top x y) v v').toNat := by
  revert v v'
  decide

/-- The entries of the Perron–Frobenius vector. -/
theorem perronVector_vertexName (hG : PointedGraph.izumi2221.IsConnected) (v : Fin 4 ⊕ Fin 4) :
    PointedGraph.perronVector PointedGraph.izumi2221 hG (vertexName v) =
      Sum.elim q2221Square.wX q2221Square.wY v := by
  obtain ⟨hd, -, hD⟩ := q2221Modulus_spec
  refine (congrFun (PointedGraph.perronVector_eq hG (δ := q2221Modulus)
    (d := fun v => Sum.elim q2221Square.wX q2221Square.wY (vertexName.symm v))
    (fun v => by cases vertexName.symm v; exacts [q2221Graded.wX_pos _, q2221Graded.wY_pos _]) rfl
    fun v => ?_) _).trans (by rw [Equiv.symm_apply_apply])
  obtain ⟨v, rfl⟩ := vertexName.surjective v
  rw [← vertexName.sum_comp]
  simp only [izumi2221_adj_vertexName, Equiv.symm_apply_apply, Fintype.sum_sum_type]
  rcases v with x | y
  · fin_cases x <;>
      simp [GradedSquare.crossRel, q2221Top, q2221Square, q2221Centre, Fin.sum_univ_four]
    field_simp
    linear_combination -hD
  · fin_cases y <;>
      simp [GradedSquare.crossRel, q2221Top, q2221Square, q2221Centre, Fin.sum_univ_four] <;>
      field_simp

/-- **The four graphs** of Izumi's subfactor, with their Perron–Frobenius weights, are those of the
square `q2221Square`.  So `q2221Side` gives the vertical edges from the even vertices of the
principal graph to the odd vertices of the other one. -/
theorem areGraphsOf_q2221Square :
    AreGraphsOf Izumi2221.pair.perronFourGraphs q2221Square vertexName
      ((Equiv.sumComm _ _).trans vertexName) where
  upper_side v := by
    refine Bool.eq_iff_iff.2 ((upper_side_iff _ _ _).trans
      ((isLevel_izumi2221.mem_oddVertices _).trans ?_))
    revert v
    decide
  lower_side w := by
    refine Bool.eq_iff_iff.2 ((lower_side_iff _ _ _).trans
      ((isLevel_izumi2221.mem_evenVertices _).trans ?_))
    revert w
    decide
  top := by decide
  bottom := by decide
  left x z := (PrincipalGraphPair.card_edge_fourGraphs _ _ _ _).trans (by revert x z; decide)
  right y u := (PrincipalGraphPair.card_edge_fourGraphs _ _ _ _).trans (by revert y u; decide)
  upperWeight := perronVector_vertexName Izumi2221.pair.isConnected_principal
  lowerWeight w := by
    refine (perronVector_vertexName Izumi2221.pair.isConnected_dualPrincipal w.swap).trans ?_
    cases w <;> rfl

/-- **The grading.**  The base vertices and the depths in `q2221Graded` are those of the two
principal graphs. -/
theorem q2221Graded_eq_depth :
    vertexName (.inl q2221Graded.x₀) = Izumi2221.pair.principal.base ∧
      vertexName (.inl q2221Graded.u₀) = Izumi2221.pair.dualPrincipal.base ∧
      (∀ v, depth Izumi2221.pair.principal (vertexName v) =
        (Sum.elim q2221Graded.dX q2221Graded.dY v : ℕ)) ∧
      ∀ w, depth Izumi2221.pair.dualPrincipal (vertexName w) =
        (Sum.elim q2221Graded.dU q2221Graded.dZ w : ℕ) := by
  refine ⟨rfl, rfl, fun v => (isLevel_izumi2221.depth_eq _).trans ?_,
    fun w => (isLevel_izumi2221.depth_eq _).trans ?_⟩
  · revert v
    decide
  · revert w
    decide

end Published2.Links.Izumi2221
