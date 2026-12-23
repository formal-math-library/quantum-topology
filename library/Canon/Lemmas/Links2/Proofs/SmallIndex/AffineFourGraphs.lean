/-
The square of the affine subfactor of index five and the official four graphs.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.SquareNames
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineSquare
import Canon.Published2.AffineSubfactor
import Canon.Published2.PrincipalGraphPair.Perron

/-!
# The four graphs of the affine subfactor of index five

The square `SmallIndexSubfactors.affineSquare` and the official four graphs of the subfactor
`ℤ/4 ⊂ ℤ/5 ⋊ ℤ/4`, with their Perron–Frobenius weights, agree once the vertices are named.  Two ends
of the graph are dual to each other; the names of the vertices below take care of this, so that the
square has the same edges on its four sides.

## Main definitions

* `Published2.Links.AffineSubfactor.upperName`, `Published2.Links.AffineSubfactor.lowerName`: the
  names of the vertices of the two principal graphs.

## Main results

* `Published2.Links.AffineSubfactor.principalGraph_adj`: the edges of the principal graph.
* `Published2.Links.AffineSubfactor.areGraphsOf_affineSquare`: the four graphs and their weights.
* `Published2.Links.AffineSubfactor.affineGraded_eq_depth`: the base vertices and the depths.
-/

namespace Published2.Links.AffineSubfactor

open SmallIndexSubfactors Published2.AffineSubfactor Published2.PointedGraph SquareNames

/-- The vertices of the principal graph, even ones first. -/
def upperName : Fin 5 ⊕ Fin 4 ≃ Fin 9 where
  toFun := Sum.elim ![0, 2, 6, 7, 8] ![1, 3, 4, 5]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4]
  left_inv := by decide
  right_inv := by decide

/-- The vertices of the dual principal graph, odd ones first. -/
def lowerName : Fin 4 ⊕ Fin 5 ≃ Fin 9 where
  toFun := Sum.elim ![1, 3, 5, 4] ![0, 2, 6, 8, 7]
  invFun := ![.inr 0, .inl 0, .inr 1, .inl 1, .inl 3, .inl 2, .inr 2, .inr 4, .inr 3]
  left_inv := by decide
  right_inv := by decide

theorem isLevel_principalGraph : IsLevel principalGraph ![0, 1, 2, 3, 3, 3, 4, 4, 4] :=
  ⟨rfl, by decide, by decide⟩

/-- **The principal graph** joins an even and an odd vertex as `affineAdj` does. -/
theorem principalGraph_adj (v v' : Fin 5 ⊕ Fin 4) :
    principalGraph.adj (upperName v) (upperName v') =
      (GradedSquare.crossRel affineAdj (fun y x => affineAdj x y) v v').toNat := by
  revert v v'
  decide

/-- The entries of the Perron–Frobenius vector. -/
theorem perronVector_upperName (hG : principalGraph.IsConnected) (v : Fin 5 ⊕ Fin 4) :
    perronVector principalGraph hG (upperName v) =
      Sum.elim affineSquare.wX affineSquare.wY v := by
  have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine (congrFun (perronVector_eq hG (δ := √5)
    (d := fun v => Sum.elim affineSquare.wX affineSquare.wY (upperName.symm v))
    (fun v => by cases upperName.symm v; exacts [affineGraded.wX_pos _, affineGraded.wY_pos _]) rfl
    fun v => ?_) _).trans (by rw [Equiv.symm_apply_apply])
  obtain ⟨v, rfl⟩ := upperName.surjective v
  rw [← upperName.sum_comp]
  simp only [principalGraph_adj, Equiv.symm_apply_apply, Fintype.sum_sum_type]
  rcases v with x | y
  · fin_cases x <;>
      simp [GradedSquare.crossRel, affineAdj, affineSquare, Fin.sum_univ_succ]
    ring
  · fin_cases y <;>
      simp [GradedSquare.crossRel, affineAdj, affineSquare, Fin.sum_univ_succ, h5]
    all_goals norm_num

/-- **The four graphs** of the affine subfactor of index five, with their Perron–Frobenius weights,
are those of the square `affineSquare`. -/
theorem areGraphsOf_affineSquare :
    AreGraphsOf pair.perronFourGraphs affineSquare upperName lowerName where
  upper_side v := by
    refine Bool.eq_iff_iff.2 ((upper_side_iff _ _ _).trans
      ((isLevel_principalGraph.mem_oddVertices _).trans ?_))
    revert v
    decide
  lower_side w := by
    refine Bool.eq_iff_iff.2 ((lower_side_iff _ _ _).trans
      ((isLevel_principalGraph.mem_evenVertices _).trans ?_))
    revert w
    decide
  top := by decide
  bottom := by decide
  left x z := (PrincipalGraphPair.card_edge_fourGraphs _ _ _ _).trans (by revert x z; decide)
  right y u := (PrincipalGraphPair.card_edge_fourGraphs _ _ _ _).trans (by revert y u; decide)
  upperWeight := perronVector_upperName pair.isConnected_principal
  lowerWeight w := by
    have h := perronVector_upperName pair.isConnected_dualPrincipal
      (upperName.symm (lowerName w))
    rw [Equiv.apply_symm_apply] at h
    refine h.trans ?_
    rcases w with z | u
    · fin_cases z <;> rfl
    · fin_cases u <;> rfl

/-- **The grading.**  The base vertices and the depths in `affineGraded` are those of the two
principal graphs. -/
theorem affineGraded_eq_depth :
    upperName (.inl affineGraded.x₀) = pair.principal.base ∧
      lowerName (.inr affineGraded.u₀) = pair.dualPrincipal.base ∧
      (∀ v, depth pair.principal (upperName v) =
        (Sum.elim affineGraded.dX affineGraded.dY v : ℕ)) ∧
      ∀ w, depth pair.dualPrincipal (lowerName w) =
        (Sum.elim affineGraded.dZ affineGraded.dU w : ℕ) := by
  refine ⟨rfl, rfl, fun v => (isLevel_principalGraph.depth_eq _).trans ?_,
    fun w => (isLevel_principalGraph.depth_eq _).trans ?_⟩
  · revert v
    decide
  · revert w
    decide

end Published2.Links.AffineSubfactor
