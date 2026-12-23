/-
The boundary circle of a disc with boundary in a subset.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryCycle
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscLoop

/-!
# The boundary circle of a disc

## Main result

* `FurtherNotions.SkeinCountTests.exists_boundary_eq_loopChain`: the boundary of the class of a disc is
  its boundary circle, run once counterclockwise.
-/

noncomputable section

open AlgebraicTopology Canon.Models.CayleyDisc Set SkeinCount

namespace FurtherNotions.SkeinCountTests

/-- **The boundary of a disc** is its boundary circle. -/
theorem exists_boundary_eq_loopChain {Y : Type} [TopologicalSpace Y] {L : Set Y} {f : ℂ → Y}
    {A : relativeHomology ℤ (univ : Set Y) L (subset_univ L) 2}
    (hA : HasClass L (fun p : Surface => f (val p)) A) :
    ∃ c : C(Circle, L), (∀ w : Circle, (c w : Y) = f w) ∧
      (relativeHomology.boundary ℤ univ L (subset_univ L) 1).hom A =
        cycleClass ℤ (singularChainComplexB ℤ L) 1
          ((singularChainLinearEquivFinsupp ℤ L 1).symm (loopChain c)) := by
  obtain ⟨c, hc, h⟩ := hA.boundary_eq_sum (n := 1) (γ := fun _ => discLoop)
    (fun _ => ⟨contMDiff_discLoop, periodic_discLoop⟩)
    (fun _ t => ⟨discLoop_mem_boundary t, boundarySpeed_discLoop_pos t⟩) fun p hp => by
      obtain ⟨t, ht, hu⟩ := existsUnique_discLoop hp
      exact ⟨(0, t), ht, fun q hq => Prod.ext (Subsingleton.elim _ _) (hu _ hq)⟩
  refine ⟨c 0, fun w => ?_, h.trans (Fin.sum_univ_one _)⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = w :=
    ⟨Complex.arg w / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  refine (hc 0 t).trans (congrArg f ?_)
  rw [val_discLoop, rim, Circle.coe_exp]
  push_cast
  rfl

end FurtherNotions.SkeinCountTests

end
