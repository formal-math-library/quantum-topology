import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.GradedSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FiveSquares
import Canon.Published2.AlternatingFive.Pair

/-!
# The four graphs of the pair of `A₄ < A₅`

The square `SmallIndexSubfactors.a5Square` of the proofs has the dual principal graph of `A₄ < A₅`
above and the principal graph below. It is the official 4-partite graph of the dual pair, whose
weights are the dimensions.

## Main statements

* `Published2.Links.AlternatingFive.dualPrincipalGraph_adj_dualVertex`,
  `Published2.Links.AlternatingFive.principalGraph_adj_principalVertex`: the edges.
* `Published2.Links.AlternatingFive.isFourPartiteGraph_a5Graded`: the square.
-/

open SmallIndexSubfactors

namespace Published2.Links.AlternatingFive

open Published2.Links.SmallIndexSubfactors BiunitarySquare

/-- The vertices of the dual principal graph, the even ones first. -/
def dualVertex : Fin 7 ⊕ Fin 4 ≃ Fin 11 where
  toFun := Sum.elim ![0, 9, 10, 4, 2, 5, 6] ![1, 7, 8, 3]
  invFun := ![.inl 0, .inr 0, .inl 4, .inr 3, .inl 3, .inl 5, .inl 6, .inr 1, .inr 2, .inl 1,
    .inl 2]
  left_inv := by decide
  right_inv := by decide

/-- The vertices of the principal graph, the odd ones first. -/
def principalVertex : Fin 4 ⊕ Fin 5 ≃ Fin 9 where
  toFun := Sum.elim ![1, 7, 8, 3] ![0, 4, 5, 2, 6]
  invFun := ![.inr 0, .inl 0, .inr 3, .inl 3, .inr 1, .inr 2, .inr 4, .inl 1, .inl 2]
  left_inv := by decide
  right_inv := by decide

/-- The edges `a5Top` are those of the dual principal graph of `A₄ < A₅`. -/
theorem dualPrincipalGraph_adj_dualVertex (v v' : Fin 7 ⊕ Fin 4) :
    Published2.AlternatingFive.pair.dualPrincipal.adj (dualVertex v) (dualVertex v') =
      edges a5Top v v' := by
  revert v v'
  decide +kernel

/-- The edges `a5Res` are those of the principal graph of `A₄ < A₅`. -/
theorem principalGraph_adj_principalVertex (w w' : Fin 4 ⊕ Fin 5) :
    Published2.AlternatingFive.pair.principal.adj (principalVertex w) (principalVertex w') =
      edges a5Res w w' := by
  revert w w'
  decide +kernel

/-- **The square of `A₄ < A₅`** in the proofs is the official 4-partite graph of the dual pair. -/
theorem isFourPartiteGraph_a5Graded :
    IsFourPartiteGraph a5Graded Published2.AlternatingFive.pair.swap
      Published2.AlternatingFive.pair.swap.perronFourGraphs dualVertex principalVertex := by
  have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine isFourPartiteGraph_perron (δ := √5) (δ' := √5) dualPrincipalGraph_adj_dualVertex
    principalGraph_adj_principalVertex (by decide +kernel) (by decide +kernel) rfl rfl (by decide)
    (by decide) (fun x => ?_) (fun y => ?_) (fun z => ?_) (fun u => ?_) rfl rfl
  · fin_cases x <;> simp [a5Square, a5Top, Fin.sum_univ_succ] <;> ring
  · fin_cases y <;> simp [a5Square, a5Top, Fin.sum_univ_succ, ← mul_assoc, h5] <;> norm_num
  · fin_cases z <;> simp [a5Square, a5Res, Fin.sum_univ_succ, ← mul_assoc, h5] <;> norm_num
  · fin_cases u <;> simp [a5Square, a5Res, Fin.sum_univ_succ] <;> ring

end Published2.Links.AlternatingFive
