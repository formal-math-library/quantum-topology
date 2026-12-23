/-
The word metric of a word-hyperbolic group.
-/
import Canon.Lemmas.GroupTheory.DehnFilling.Projection
import Canon.Lemmas.FurtherNotions.FlowSpace.Boundary
import Canon.Lemmas.FurtherNotions.FlowSpace.WordLine

/-!
# The word metric is a hyperbolic metric

## Main results

* `FurtherNotions.FlowSpace.exists_isHyperbolicMetric`
-/

open SimpleGraph (mulCayley connected_mulCayley)
open DehnFilling (wordMetric)

namespace FurtherNotions.FlowSpace

variable {G : Type*} [Group G] {S : Set G}

theorem exists_isHyperbolicMetric (hG : Group.IsWordHyperbolic G) (hfin : S.Finite)
    (hS : Subgroup.closure S = ⊤) : ∃ δ, @IsHyperbolicMetric G _ (wordMetric hS) δ := by
  obtain ⟨δ, hδ⟩ := exists_fourPoint_word hG hfin hS
  let _ := wordMetric hS
  have hd : ∀ x y : G, dist x y = (mulCayley S).dist x y := fun _ _ => rfl
  refine ⟨δ, fun g x y => ?_, fun x y z w => ?_, fun r => ?_, fun g g' => ?_⟩
  · rw [hd, hd, SimpleGraph.dist_mulCayley_mul_left hS]
  · simp only [hd]
    exact_mod_cast hδ x y z w
  · refine (SimpleGraph.finite_setOf_dist_mulCayley_le hS hfin 1 ⌊r⌋₊).subset fun g hg => ?_
    exact Nat.le_floor hg
  · obtain ⟨p, hp⟩ := (connected_mulCayley hS).exists_walk_length_eq_dist g g'
    have key : ∀ i j, i ≤ j → j ≤ p.length → dist (p.getVert i) (p.getVert j) = |(i : ℝ) - j| := by
      intro i j hij hj
      rw [hd, p.dist_getVert_getVert_of_length_eq_dist hp (connected_mulCayley hS) hij hj,
        Nat.cast_sub hij, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hij))]
    refine ⟨p.length, p.getVert, p.getVert_zero, p.getVert_length, fun i hi j hj => ?_⟩
    rcases le_total i j with h | h
    · exact key i j h hj
    · rw [dist_comm, abs_sub_comm]
      exact key j i h hi

end FurtherNotions.FlowSpace
