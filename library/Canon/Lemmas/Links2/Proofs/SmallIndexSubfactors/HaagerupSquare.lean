/-
The four graphs of the Haagerup pair.
-/
import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.GradedSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Haagerup
import Canon.Published2.Haagerup.Index
import Canon.Published2.Haagerup.Pair

/-!
# The four graphs of the Haagerup pair

The proof that the Haagerup pair determines its subfactor uses the four graphs of the pair with
depths and weights, `SmallIndexSubfactors.haagerupGraded`, and the same for the dual pair,
`SmallIndexSubfactors.haagerupDual`.  They are the official 4-partite graphs, whose weights are the
dimensions.

## Main results

* `Published2.Links.Haagerup.haagerupD_eq`: the index.
* `Published2.Links.Haagerup.isFourPartiteGraph_haagerupGraded`: the square of the pair, with its
  depths and weights.
* `Published2.Links.Haagerup.isFourPartiteGraph_haagerupDual`: the square of the dual pair.
* `Published2.Links.Haagerup.card_edge_haagerupLeft`: the vertical edges on one side.
-/

open SmallIndexSubfactors

namespace Published2.Links.Haagerup

open Published2.Links.SmallIndexSubfactors BiunitarySquare

/-- **The square of the norm of the Haagerup graphs** is the official index of the Haagerup
subfactor. -/
theorem haagerupD_eq : haagerupD = Published2.Haagerup.index :=
  rfl

/-- The vertices of the principal graph, the even ones first. -/
def principalVertex : Fin 6 ⊕ Fin 4 ≃ Fin 10 where
  toFun := Sum.elim ![0, 6, 9, 2, 4, 7] ![1, 3, 5, 8]
  invFun := ![.inl 0, .inr 0, .inl 3, .inr 1, .inl 4, .inr 2, .inl 1, .inl 5, .inr 3, .inl 2]
  left_inv := by decide
  right_inv := by decide

/-- The vertices of the dual principal graph, the odd ones first. -/
def dualVertex : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun := Sum.elim ![1, 3, 6, 7] ![0, 2, 4, 5]
  invFun := ![.inr 0, .inl 0, .inr 1, .inl 1, .inr 2, .inr 3, .inl 2, .inl 3]
  left_inv := by decide
  right_inv := by decide

/-- The square of the index in terms of the index. -/
theorem haagerupD_sq : haagerupD ^ 2 = 5 * haagerupD - 3 := by
  have h : (√13 : ℝ) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  unfold haagerupD
  linear_combination h / 4

/-- **The square of the Haagerup pair** in the proofs is its official 4-partite graph: the vertices
correspond so that the edges of the four graphs, the weights, the depths and the base vertices
agree. -/
theorem isFourPartiteGraph_haagerupGraded :
    IsFourPartiteGraph haagerupGraded Published2.Haagerup.pair
      Published2.Haagerup.pair.perronFourGraphs principalVertex dualVertex := by
  have hD : ∀ q, √haagerupD * (√haagerupD * q) = haagerupD * q := fun q => by
    rw [← mul_assoc, Real.mul_self_sqrt (by linarith [four_lt_haagerupD])]
  refine isFourPartiteGraph_perron (δ := √haagerupD) (δ' := √haagerupD)
    (show ∀ v v', _ = edges haagerupTop v v' by decide +kernel)
    (show ∀ w w', _ = edges haagerupRes w w' by decide +kernel)
    (show ∀ x z, _ = (haagerupLeft x z).toNat by decide +kernel)
    (show ∀ y u, _ = (haagerupRes y u).toNat by decide +kernel) rfl rfl
    (show ∀ v, v ≠ .inl 0 → ∃ v', edges haagerupTop v v' ≠ 0 ∧
      Sum.elim ![0, 6, 6, 2, 4, 4] ![1, 3, 5, 5] v =
        Sum.elim ![0, 6, 6, 2, 4, 4] ![1, 3, 5, 5] v' + 1 by decide)
    (show ∀ w, w ≠ .inr 0 → ∃ w', edges haagerupRes w w' ≠ 0 ∧
      Sum.elim ![1, 3, 5, 5] ![0, 2, 4, 4] w =
        Sum.elim ![1, 3, 5, 5] ![0, 2, 4, 4] w' + 1 by decide)
    (fun x => ?_) (fun y => ?_) (fun z => ?_) (fun u => ?_) rfl rfl
  · fin_cases x <;> simp [Fin.sum_univ_four, haagerupSquare, haagerupTop] <;> ring
  · fin_cases y <;> simp [Fin.sum_univ_six, haagerupSquare, haagerupTop, hD] <;>
      first | linear_combination -hD 1 | linear_combination -haagerupD_sq
  · fin_cases z <;> simp [Fin.sum_univ_four, haagerupSquare, haagerupRes, hD] <;>
      first | linear_combination -hD 1 | linear_combination -haagerupD_sq
  · fin_cases u <;> simp [Fin.sum_univ_four, haagerupSquare, haagerupRes] <;> ring

/-- **The square of the dual of the Haagerup pair** in the proofs is the official 4-partite graph of
the dual pair. -/
theorem isFourPartiteGraph_haagerupDual :
    IsFourPartiteGraph haagerupDual Published2.Haagerup.pair.swap
      Published2.Haagerup.pair.swap.perronFourGraphs ((Equiv.sumComm _ _).trans dualVertex)
      ((Equiv.sumComm _ _).trans principalVertex) :=
  isFourPartiteGraph_haagerupGraded.swap _ _

/-- **The twisted edges**: `haagerupLeft` tells the vertical edges of the official 4-partite graph
from the even vertices of the principal graph to the odd vertices of the dual principal graph. -/
theorem card_edge_haagerupLeft (x : Fin 6) (z : Fin 4) :
    Fintype.card (Published2.Haagerup.pair.perronFourGraphs.Edge (principalVertex (.inl x))
      (dualVertex (.inl z))) = (haagerupLeft x z).toNat :=
  isFourPartiteGraph_haagerupGraded.left x z

end Published2.Links.Haagerup
