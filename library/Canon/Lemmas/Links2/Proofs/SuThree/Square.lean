/-
The four graphs of the pair of `su(3)` at level four.
-/
import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.GradedSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SuThreeFour
import Canon.Published2.SuThree.GraphPair

/-!
# The four graphs of `su(3)` at level four

The proof that the pair of principal graphs of `su(3)` at level four determines its subfactor uses
tables of edges and the four graphs of the pair with depths and weights,
`SmallIndexSubfactors.suThreeFourGraded`.  They are the official 4-partite graph, whose weights are
the dimensions.

## Main statements

* `Published2.Links.SuThree.principalGraph_adj_vertex`: the edges of the principal graph.
* `Published2.Links.SuThree.graphPair_adj_dual`: the edges out of the dual vertices.
* `Published2.Links.SuThree.isFourPartiteGraph_suThreeFourGraded`: the square.
-/

open SmallIndexSubfactors

namespace Published2.Links.SuThree

open Published2.Links.SmallIndexSubfactors BiunitarySquare

/-- The vertices of the principal graph, the even ones first. -/
def vertex : Fin 5 ⊕ Fin 5 ≃ Published2.SuThree.Vertex 4 where
  toFun := Sum.elim ![⟨(0, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(0, 3), by decide⟩,
    ⟨(2, 2), by decide⟩, ⟨(3, 0), by decide⟩] ![⟨(1, 0), by decide⟩, ⟨(0, 2), by decide⟩,
    ⟨(2, 1), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(4, 0), by decide⟩]
  invFun l := ![![.inl 0, .inl 0, .inr 1, .inl 2, .inl 0],
    ![.inr 0, .inl 1, .inl 0, .inr 3, .inl 0], ![.inl 0, .inr 2, .inl 3, .inl 0, .inl 0],
    ![.inl 4, .inl 0, .inl 0, .inl 0, .inl 0], ![.inr 4, .inl 0, .inl 0, .inl 0, .inl 0]]
      l.1.1 l.1.2
  left_inv := by decide
  right_inv := by decide

/-- The table `suThreeFourTop` has the edges of the principal graph. -/
theorem principalGraph_adj_vertex (v v' : Fin 5 ⊕ Fin 5) :
    (Published2.SuThree.principalGraph 4).adj (vertex v) (vertex v') =
      edges suThreeFourTop v v' := by
  revert v v'
  decide +kernel

/-- The table `suThreeFourLeft` has the edges out of the dual of a vertex. -/
theorem graphPair_adj_dual (x z : Fin 5) : let P := Published2.SuThree.graphPair 4
    P.adj (P.dual (.inl (vertex (.inl x)))) (P.dual (.inr (vertex (.inr z)))) =
      (suThreeFourLeft x z).toNat := by
  revert x z
  decide +kernel

/-- **The square of the pair of `su(3)` at level four** in the proofs is its official 4-partite
graph. -/
theorem isFourPartiteGraph_suThreeFourGraded :
    IsFourPartiteGraph suThreeFourGraded (Published2.SuThree.graphPair 4)
      (Published2.SuThree.graphPair 4).perronFourGraphs vertex
      ((Equiv.sumComm _ _).trans vertex) := by
  have hc := suTwoFiveD_cubic
  refine isFourPartiteGraph_perron (δ := suTwoFiveD) (δ' := suTwoFiveD) principalGraph_adj_vertex
    (fun w w' => (principalGraph_adj_vertex w.swap w'.swap).trans ?_) graphPair_adj_dual
    (show ∀ y u, _ = (suThreeFourLeft u y).toNat by decide +kernel) rfl rfl
    (show ∀ v, v ≠ .inl 0 → ∃ v', edges suThreeFourTop v v' ≠ 0 ∧
      Sum.elim ![0, 2, 4, 4, 4] ![1, 3, 3, 5, 5] v =
        Sum.elim ![0, 2, 4, 4, 4] ![1, 3, 3, 5, 5] v' + 1 by decide)
    (show ∀ w, w ≠ .inr 0 → ∃ w', edges (fun z u => suThreeFourTop u z) w w' ≠ 0 ∧
      Sum.elim ![1, 3, 3, 5, 5] ![0, 2, 4, 4, 4] w =
        Sum.elim ![1, 3, 3, 5, 5] ![0, 2, 4, 4, 4] w' + 1 by decide)
    (fun x => ?_) (fun y => ?_) (fun z => ?_) (fun u => ?_) rfl rfl
  · rcases w with _ | _ <;> rcases w' with _ | _ <;> rfl
  · fin_cases x <;> simp [Fin.sum_univ_five, suThreeFourTop] <;>
      first | ring1 | linear_combination hc | linear_combination -hc
  · fin_cases y <;> simp [Fin.sum_univ_five, suThreeFourTop] <;>
      first | ring1 | linear_combination hc | linear_combination -hc
  · fin_cases z <;> simp [Fin.sum_univ_five, suThreeFourTop] <;>
      first | ring1 | linear_combination hc | linear_combination -hc
  · fin_cases u <;> simp [Fin.sum_univ_five, suThreeFourTop] <;>
      first | ring1 | linear_combination hc | linear_combination -hc

end Published2.Links.SuThree
