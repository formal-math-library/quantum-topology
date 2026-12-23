import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.GradedSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FiveSquares
import Canon.Published2.SymmetricFive.Pair

/-!
# The four graphs of the pair of `S₄ < S₅`

The square `SmallIndexSubfactors.s5Square` of the proofs has the dual principal graph of `S₄ < S₅`
above and the principal graph below. It is the official 4-partite graph of the dual pair, whose
weights are the dimensions.

## Main statements

* `Published2.Links.SymmetricFive.dualPrincipalGraph_adj_dualVertex`,
  `Published2.Links.SymmetricFive.principalGraph_adj_principalVertex`: the edges.
* `Published2.Links.SymmetricFive.isFourPartiteGraph_s5Graded`: the square.
-/

open SmallIndexSubfactors

namespace Published2.Links.SymmetricFive

open Published2.Links.SmallIndexSubfactors BiunitarySquare

/-- The vertices of the dual principal graph, the even ones first. -/
def dualVertex : Fin 8 ⊕ Fin 5 ≃ Fin 13 where
  toFun := Sum.elim ![0, 12, 10, 5, 9, 2, 8, 4] ![1, 11, 6, 3, 7]
  invFun := ![.inl 0, .inr 0, .inl 5, .inr 3, .inl 7, .inl 3, .inr 2, .inr 4, .inl 6, .inl 4,
    .inl 2, .inr 1, .inl 1]
  left_inv := by decide
  right_inv := by decide

/-- The vertices of the principal graph, the odd ones first. -/
def principalVertex : Fin 5 ⊕ Fin 7 ≃ Fin 12 where
  toFun := Sum.elim ![1, 10, 6, 3, 7] ![0, 11, 2, 9, 4, 8, 5]
  invFun := ![.inr 0, .inl 0, .inr 2, .inl 3, .inr 4, .inr 6, .inl 2, .inl 4, .inr 5, .inr 3,
    .inl 1, .inr 1]
  left_inv := by decide
  right_inv := by decide

/-- The edges `s5Adj` are those of the dual principal graph of `S₄ < S₅`. -/
theorem dualPrincipalGraph_adj_dualVertex (v v' : Fin 8 ⊕ Fin 5) :
    Published2.SymmetricFive.pair.dualPrincipal.adj (dualVertex v) (dualVertex v') =
      edges s5Adj v v' := by
  revert v v'
  decide +kernel

/-- The edges `s5Res` are those of the principal graph of `S₄ < S₅`. -/
theorem principalGraph_adj_principalVertex (w w' : Fin 5 ⊕ Fin 7) :
    Published2.SymmetricFive.pair.principal.adj (principalVertex w) (principalVertex w') =
      edges s5Res w w' := by
  revert w w'
  decide +kernel

/-- **The square of `S₄ < S₅`** in the proofs is the official 4-partite graph of the dual pair. -/
theorem isFourPartiteGraph_s5Graded :
    IsFourPartiteGraph s5Graded Published2.SymmetricFive.pair.swap
      Published2.SymmetricFive.pair.swap.perronFourGraphs dualVertex principalVertex := by
  have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine isFourPartiteGraph_perron (δ := √5) (δ' := √5) dualPrincipalGraph_adj_dualVertex
    principalGraph_adj_principalVertex (by decide +kernel) (by decide +kernel) rfl rfl (by decide)
    (by decide) (fun x => ?_) (fun y => ?_) (fun z => ?_) (fun u => ?_) rfl rfl
  · fin_cases x <;> simp [s5Square, s5Adj, Fin.sum_univ_succ] <;> ring
  · fin_cases y <;> simp [s5Square, s5Adj, Fin.sum_univ_succ, ← mul_assoc, h5] <;> norm_num
  · fin_cases z <;> simp [s5Square, s5Res, Fin.sum_univ_succ, ← mul_assoc, h5] <;> norm_num
  · fin_cases u <;> simp [s5Square, s5Res, Fin.sum_univ_succ] <;> ring

end Published2.Links.SymmetricFive
