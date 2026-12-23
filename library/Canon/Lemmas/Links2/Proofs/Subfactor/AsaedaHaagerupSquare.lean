/-
The square of the Asaeda–Haagerup pair and the official four graphs.
-/
import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.GradedSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AsaedaHaagerup
import Canon.Published2.AsaedaHaagerup.FourGraphs

/-!
# The four graphs of the Asaeda–Haagerup subfactor

The square `SmallIndexSubfactors.ahSquare` and the official four graphs of the Asaeda–Haagerup
subfactor agree once the vertices are named.

## Main definitions

* `Published2.Links.AsaedaHaagerup.upperName`, `Published2.Links.AsaedaHaagerup.lowerName`: the
  names of the vertices of the two principal graphs.

## Main results

* `Published2.Links.AsaedaHaagerup.principal_adj`, `Published2.Links.AsaedaHaagerup.dual_adj`: the
  principal graphs.
* `Published2.Links.AsaedaHaagerup.isFourPartiteGraph_ahGraded`: the four graphs with their weights,
  depths and base vertices.
* `Published2.Links.AsaedaHaagerup.isFourPartiteGraph_ahDual`: the same for the dual subfactor.
-/

open SmallIndexSubfactors Published2.AsaedaHaagerup Published2.PointedGraph

namespace Published2.Links.AsaedaHaagerup

open SquareNames Published2.Links.SmallIndexSubfactors

/-- The vertices of the first graph, even ones first. -/
def upperName : Fin 9 ⊕ Fin 6 ≃ Fin 15 where
  toFun := Sum.elim ![0, 2, 4, 6, 11, 8, 13, 14, 10] ![1, 3, 5, 7, 12, 9]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1, .inl 2, .inr 2, .inl 3, .inr 3, .inl 5, .inr 5,
    .inl 8, .inl 4, .inr 4, .inl 6, .inl 7]
  left_inv := by decide
  right_inv := by decide

/-- The vertices of the second graph, odd ones first. -/
def lowerName : Fin 6 ⊕ Fin 6 ≃ Fin 12 where
  toFun := Sum.elim ![1, 3, 5, 11, 7, 9] ![0, 2, 4, 6, 10, 8]
  invFun := ![.inr 0, .inl 0, .inr 1, .inl 1, .inr 2, .inl 2, .inr 3, .inl 4, .inr 5, .inl 5,
    .inr 4, .inl 3]
  left_inv := by decide
  right_inv := by decide

theorem isLevel_principal : IsLevel graphPair.principal
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6, 7, 8, 8] :=
  ⟨rfl, by decide, by decide⟩

theorem isLevel_dualPrincipal : IsLevel graphPair.dualPrincipal
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 6, 7] :=
  ⟨rfl, by decide, by decide⟩

theorem beta_sq : beta ^ 2 = ahD := Real.sq_sqrt (by positivity)

theorem sqrt_beta_sq : √(beta ^ 2) = beta := Real.sqrt_sq (Real.sqrt_nonneg _)

/-- **The principal graph** of the Asaeda–Haagerup subfactor joins an even and an odd vertex as
`ahTop` does. -/
theorem principal_adj (v v' : Fin 9 ⊕ Fin 6) :
    PointedGraph.asaedaHaagerup.adj (upperName v) (upperName v') =
      (GradedSquare.crossRel ahTop (fun y x => ahTop x y) v v').toNat := by
  revert v v'
  decide

/-- **The dual principal graph** of the Asaeda–Haagerup subfactor joins an odd and an even vertex as
`ahRes` does. -/
theorem dual_adj (w w' : Fin 6 ⊕ Fin 6) :
    PointedGraph.asaedaHaagerupDual.adj (lowerName w) (lowerName w') =
      (GradedSquare.crossRel ahRes (fun u z => ahRes z u) w w').toNat := by
  revert w w'
  decide

/-- **The four graphs** of the Asaeda–Haagerup subfactor, with their Perron–Frobenius weights, are
those of the square `ahGraded`, which also has their depths and base vertices.  So `ahLeft` gives
the vertical edges from the even vertices of the principal graph to the odd vertices of the other
one. -/
theorem isFourPartiteGraph_ahGraded :
    IsFourPartiteGraph ahGraded graphPair fourGraphs upperName lowerName where
  upper_side v := by
    refine Bool.eq_iff_iff.2 ((upper_side_iff _ _ _).trans
      ((isLevel_principal.mem_oddVertices _).trans ?_))
    revert v
    decide
  lower_side w := by
    refine Bool.eq_iff_iff.2 ((lower_side_iff _ _ _).trans
      ((isLevel_dualPrincipal.mem_evenVertices _).trans ?_))
    revert w
    decide
  top := by decide
  bottom := by decide
  left x z := (PrincipalGraphPair.card_edge_fourGraphs _ _ _ _).trans (by revert x z; decide)
  right y u := (PrincipalGraphPair.card_edge_fourGraphs _ _ _ _).trans (by revert y u; decide)
  upperWeight v := by
    change weight (.inl (upperName v)) = _
    rcases v with x | y
    · fin_cases x <;> simp [weight, upperName, ahSquare, ← beta_sq]
    · fin_cases y <;> simp [weight, upperName, ahSquare, ← beta_sq, sqrt_beta_sq] <;> ring
  lowerWeight w := by
    change weight (.inr (lowerName w)) = _
    rcases w with z | u
    · fin_cases z <;> simp [weight, lowerName, ahSquare, ← beta_sq, sqrt_beta_sq] <;> ring
    · fin_cases u <;> simp [weight, lowerName, ahSquare, ← beta_sq]
  exists_eq_fourGraphs := ⟨_, _, rfl⟩
  depth_principal v := by
    rw [isLevel_principal.depth_eq]
    revert v
    decide
  depth_dualPrincipal w := by
    rw [isLevel_dualPrincipal.depth_eq]
    revert w
    decide
  base_principal := rfl
  base_dualPrincipal := rfl

/-- **The dual subfactor.**  The pair of the two principal graphs in the other order has the four
graphs of the square `ahDual`. -/
theorem isFourPartiteGraph_ahDual : IsFourPartiteGraph ahDual graphPair.swap
    (graphPair.swap.fourGraphs (fun x => weight x.swap) fun _ => weight_pos _)
    ((Equiv.sumComm _ _).trans lowerName) ((Equiv.sumComm _ _).trans upperName) :=
  isFourPartiteGraph_ahGraded.swap (hd := weight_pos) _ _

end Published2.Links.AsaedaHaagerup
