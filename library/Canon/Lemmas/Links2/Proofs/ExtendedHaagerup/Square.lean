import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.GradedSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ExtendedHaagerup
import Canon.Published2.ExtendedHaagerup.Pair

/-!
# The four graphs of the extended Haagerup pair

The proof that the extended Haagerup pair determines its subfactor uses the four graphs of the pair
with depths and weights, `SmallIndexSubfactors.ehGraded`, and the same for the dual pair,
`SmallIndexSubfactors.ehDual`. They are the official 4-partite graphs, whose weights are the
dimensions.

## Main statements

* `Published2.Links.ExtendedHaagerup.extendedHaagerup_adj_principalVertex`,
  `Published2.Links.ExtendedHaagerup.extendedHaagerupDual_adj_dualVertex`: the edges.
* `Published2.Links.ExtendedHaagerup.isFourPartiteGraph_ehGraded`: the square of the pair.
* `Published2.Links.ExtendedHaagerup.isFourPartiteGraph_ehDual`: the square of the dual pair.
-/

open SmallIndexSubfactors

namespace Published2.Links.ExtendedHaagerup

open Published2.Links.SmallIndexSubfactors BiunitarySquare

/-- The vertices of the principal graph, the even ones first. -/
def principalVertex : Fin 8 ⊕ Fin 6 ≃ Fin 14 where
  toFun := Sum.elim ![0, 2, 4, 6, 8, 11, 10, 13] ![1, 3, 5, 7, 9, 12]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1, .inl 2, .inr 2, .inl 3, .inr 3, .inl 4, .inr 4,
    .inl 6, .inl 5, .inr 5, .inl 7]
  left_inv := by decide
  right_inv := by decide

/-- The vertices of the dual principal graph, the odd ones first. -/
def dualVertex : Fin 6 ⊕ Fin 6 ≃ Fin 12 where
  toFun := Sum.elim ![1, 3, 5, 7, 10, 11] ![0, 2, 4, 6, 8, 9]
  invFun := ![.inr 0, .inl 0, .inr 1, .inl 1, .inr 2, .inl 2, .inr 3, .inl 3, .inr 4, .inr 5,
    .inl 4, .inl 5]
  left_inv := by decide
  right_inv := by decide

/-- The edges `ehTop` are those of the principal graph of the extended Haagerup pair. -/
theorem extendedHaagerup_adj_principalVertex (v v' : Fin 8 ⊕ Fin 6) :
    PointedGraph.extendedHaagerup.adj (principalVertex v) (principalVertex v') =
      edges ehTop v v' := by
  revert v v'
  decide +kernel

/-- The edges `ehRes` are those of the dual principal graph of the extended Haagerup pair. -/
theorem extendedHaagerupDual_adj_dualVertex (w w' : Fin 6 ⊕ Fin 6) :
    PointedGraph.extendedHaagerupDual.adj (dualVertex w) (dualVertex w') = edges ehRes w w' := by
  revert w w'
  decide +kernel

variable {D : ℝ} (h : IsExtendedHaagerupIndex D)
include h

/-- **The square of the extended Haagerup pair** in the proofs is its official 4-partite graph. -/
theorem isFourPartiteGraph_ehGraded :
    IsFourPartiteGraph (ehGraded D h) Published2.ExtendedHaagerup.pair
      Published2.ExtendedHaagerup.pair.perronFourGraphs principalVertex dualVertex := by
  have hD : ∀ q, √D * (√D * q) = D * q := fun q => by
    rw [← mul_assoc, Real.mul_self_sqrt (by linarith [h.four_lt])]
  refine isFourPartiteGraph_perron (δ := √D) (δ' := √D) extendedHaagerup_adj_principalVertex
    extendedHaagerupDual_adj_dualVertex
    (show ∀ x z, _ = (ehLeft x z).toNat by decide +kernel)
    (show ∀ y u, _ = (ehRes y u).toNat by decide +kernel) rfl rfl
    (show ∀ v, v ≠ .inl 0 → ∃ v', edges ehTop v v' ≠ 0 ∧
      Sum.elim ![0, 2, 4, 6, 8, 8, 10, 10] ![1, 3, 5, 7, 9, 9] v =
        Sum.elim ![0, 2, 4, 6, 8, 8, 10, 10] ![1, 3, 5, 7, 9, 9] v' + 1 by decide)
    (show ∀ w, w ≠ .inr 0 → ∃ w', edges ehRes w w' ≠ 0 ∧
      Sum.elim ![1, 3, 5, 7, 9, 9] ![0, 2, 4, 6, 8, 8] w =
        Sum.elim ![1, 3, 5, 7, 9, 9] ![0, 2, 4, 6, 8, 8] w' + 1 by decide)
    (fun x => ?_) (fun y => ?_) (fun z => ?_) (fun u => ?_) rfl rfl
  · fin_cases x <;> simp [Fin.sum_univ_six, ehSquare, ehTop, ehEnd, ehBranch] <;> ring
  · fin_cases y <;> simp [Fin.sum_univ_eight, ehSquare, ehTop, ehEnd, ehBranch, hD] <;>
      first | ring1 | linear_combination (1 - D) * h.root | linear_combination -hD 1
  · fin_cases z <;> simp [Fin.sum_univ_six, ehSquare, ehRes, ehEnd, ehBranch, hD] <;>
      first | ring1 | linear_combination (1 - D) * h.root | linear_combination -hD 1
  · fin_cases u <;> simp [Fin.sum_univ_six, ehSquare, ehRes, ehEnd, ehBranch] <;> ring

/-- **The square of the dual of the extended Haagerup pair** in the proofs is the official 4-partite
graph of the dual pair. -/
theorem isFourPartiteGraph_ehDual :
    IsFourPartiteGraph (ehDual D h) Published2.ExtendedHaagerup.pair.swap
      Published2.ExtendedHaagerup.pair.swap.perronFourGraphs ((Equiv.sumComm _ _).trans dualVertex)
      ((Equiv.sumComm _ _).trans principalVertex) :=
  (isFourPartiteGraph_ehGraded h).swap _ _

end Published2.Links.ExtendedHaagerup
