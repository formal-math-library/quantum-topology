/-
The three-dimensional representation of `sl₂` on two downward strands.
-/
import Canon.KacMoody.DividedPower.Letter
import Canon.KacMoody.DividedPower.RankOne
import Canon.Lemmas.KacMoody.RankOneThreeU

/-!
# The three-dimensional representation of `sl₂` on two downward strands

The state model of the three-dimensional representation of `sl₂`, carried to the 2-category
`KacMoody.U` of `sl₂` by Brundan's substitution `KacMoody.imgUA`, gives every 2-endomorphism of
`F F 1_2` an operator, which depends only on the 2-morphism.

* `KacMoody.RankOne.stateOp_subst_eq_of_cell_eq`: two diagrams with the same class on `F F 1_2`
  have the same value at the state with the label `x` in the middle region.
-/

namespace KacMoody.RankOne

open CategoryTheory PresentedBicategory

/-- Two spans of diagrams that give the same 2-endomorphism of `F F 1_2` in `U` of `sl₂` over
`ℤ` send the state with the label `x` in the middle region to the same combination of states. -/
theorem stateOp_subst_eq_of_cell_eq {mu : ℤ}
    (hw : (2 : ℤ) + QuantumGroup.Udot.wtDiv root [((-1 : ℤˣ), (), 2)] = mu)
    {m m' : PreCell ℤ (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ))}
    (hm : m ∈ cells ℤ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) 2
      (plainWord [((-1 : ℤˣ), (), 2)]) (plainWord [((-1 : ℤˣ), (), 2)]))
    (hm' : m' ∈ cells ℤ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) 2
      (plainWord [((-1 : ℤˣ), (), 2)]) (plainWord [((-1 : ℤˣ), (), 2)]))
    (h : (cell (R := fun lam x y => coreRel ℤ root (fun _ _ => 0) lam x y ∪
          extendedRel ℤ root coroot (fun _ _ => 1) lam x y)
        (divHom [(-1, (), 2)] 2 mu hw) (divHom [(-1, (), 2)] 2 mu hw) m hm) =
      cell (divHom [(-1, (), 2)] 2 mu hw) (divHom [(-1, (), 2)] 2 mu hw) m' hm') :
    stateOp (loc ℤ) (subst (imgUA ℤ root coroot (fun _ _ => 1)) m)
        (Finsupp.single [none, some true, none] 1) =
      stateOp (loc ℤ) (subst (imgUA ℤ root coroot (fun _ _ => 1)) m')
        (Finsupp.single [none, some true, none] 1) := by
  have h1 := congrArg
    ((substFunctor (R := fun lam x y => coreRel ℤ root (fun _ _ => 0) lam x y ∪
        extendedRel ℤ root coroot (fun _ _ => 1) lam x y)
      (R' := fun lam x y => coreRel ℤ root (fun _ _ => 0) lam x y ∪ invRel ℤ root coroot lam x y)
      (imgUA ℤ root coroot (fun _ _ => 1)) (imgUA_mem_cells ℤ root coroot (fun _ _ => 1))
      (subst_imgUA_mem_rel_of_cartanDatum sl2CartanDatum root coroot (fun _ _ => rfl) ℤ
        (fun _ _ => 0) (fun _ => rfl) (fun _ _ => by simp)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ _ => 1)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => rfl) (fun _ _ => 1)
        (fun _ _ _ => by simp))).map₂) h
  have h2 := congrArg (fun η => (stateMap (loc_mem_states (k := ℤ)) loc_exch stateOp_rel _ _ η)
    (Finsupp.single [none, some true, none] 1)) h1
  erw [substFunctor_map₂_cell, substFunctor_map₂_cell, stateMap_cell_of_mem,
    stateMap_cell_of_mem] at h2
  · exact h2
  all_goals
    refine Finsupp.single_mem_supported ℤ 1 ?_
    show IsState (act root) okLabel (2 : ℤ) [(-1, ()), (-1, ())] _
    simp [IsState, regions, regionsLeft, wordAct, okLabel, act, root]

end KacMoody.RankOne
