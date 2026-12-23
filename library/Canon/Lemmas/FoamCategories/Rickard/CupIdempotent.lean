/-
The idempotent behind the cup between two blocks is not superfluous.
-/
import Canon.Lemmas.FoamCategories.Rickard.BentCup
import Canon.Lemmas.FoamCategories.Rickard.SlTwoModel

/-!
# The idempotent behind the cup between two blocks is not superfluous

In `sl₂` at the weight `1` the cup to the right of a strand `F`, followed by the idempotent of the
two strands `F F`, differs from the cup alone
(`FoamCat.SlTwoModel.cup_one_zero_sub_notMem`): otherwise that idempotent would be the identity,
which it is not in a nilHecke ring that is not zero.
-/

open CategoryTheory PresentedBicategory KacMoody

namespace FoamCat.SlTwoModel

noncomputable section

/-- At the weight `1` the cup next to a strand `F` is changed by the idempotent of `F F`. -/
theorem cup_one_zero_sub_notMem (r : ℚˣ) :
    gen ℚ root 1 [((-1 : ℤˣ), (0 : Fin 1))] (Gen.unit 0) [] *
          blockIdem ℚ root 1 (-1) 0 2 [] [(1, 0)] -
        gen ℚ root 1 [((-1 : ℤˣ), (0 : Fin 1))] (Gen.unit 0) [] ∉
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y =>
          coreRel ℚ root zeroQ lam x y ∪ extendedRel ℚ root coroot (fun _ _ => r) lam x y)
        1 [(-1, 0)] [(-1, 0), (-1, 0), (1, 0)] := by
  intro h0
  have hR : ∀ lam x y, coreRel ℚ root zeroQ lam x y ⊆
      coreRel ℚ root zeroQ lam x y ∪ extendedRel ℚ root coroot (fun _ _ => r) lam x y :=
    fun _ _ _ => Set.subset_union_left
  have h3 := blockIdem_two_sub_smul_mem_ideal (α := root) zeroQ hR 0 (wtUp root 0 (-1) 2) 1
    (mu := 1) (by simp [act, wtUp_eq, root]) (by simpa only [one_smul] using h0)
  rw [one_smul] at h3
  exact id_ne_zero r _
    (id_Fb_two_eq_zero_of_blockIdem_sub_one (α := root) zeroQ hR 0 (-1) rfl h3)

end

end FoamCat.SlTwoModel
