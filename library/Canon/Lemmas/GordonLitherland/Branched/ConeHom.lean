/-
The cone homomorphism of a branched double cover of a push-in.
-/
import Canon.Lemmas.GordonLitherland.Branched.Frame
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# The cone homomorphism

The cone classes give a homomorphism from the first homology of the surface to the second homology
of the branched double cover.

## Main results

* `Knot.GordonLitherland.BranchFrame.exists_coneHom`.
-/

open AlgebraicTopology

noncomputable section

namespace Knot.GordonLitherland.BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}
  (D : BranchFrame F C f π)

/-- **The cone homomorphism.**  It takes the class of a cycle of the surface to its cone class. -/
theorem exists_coneHom :
    ∃ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) →ₗ[ℤ]
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
      ∀ a y, singularChainBoundary F 1 a = 0 → D.IsConeClass a y →
        φ (cycleClass ℤ (singularChainComplexB ℤ F) 1
          ((singularChainLinearEquivFinsupp ℤ F 1).symm a)) = y := by
  have hrep : ∀ u : (singularChainComplexB ℤ F).homology 1, ∃ a y,
      singularChainBoundary F 1 a = 0 ∧ D.IsConeClass a y ∧
      u = cycleClass ℤ (singularChainComplexB ℤ F) 1
        ((singularChainLinearEquivFinsupp ℤ F 1).symm a) := fun u => by
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 1 u
    have ha := singularChainBoundary_eq_zero_of_isCycle x hx
    obtain ⟨y, hy⟩ := D.exists_isConeClass ha
    exact ⟨_, y, ha, hy, by rw [LinearEquiv.symm_apply_apply]⟩
  choose a y ha hy hu using hrep
  have key : ∀ u b z, singularChainBoundary F 1 b = 0 → D.IsConeClass b z →
      u = cycleClass ℤ (singularChainComplexB ℤ F) 1
        ((singularChainLinearEquivFinsupp ℤ F 1).symm b) → y u = z := fun u b z hb hz h => by
    obtain ⟨w, hw⟩ := (cycleClass_symm_eq_iff _ _ (ha u) hb).1 ((hu u).symm.trans h)
    exact IsConeClass.eq_of_homologous D (hy u) hz hw
  have hadd : ∀ u v, y (u + v) = y u + y v := fun u v => by
    refine key _ _ _ (by rw [map_add, ha, ha, add_zero]) (IsConeClass.add D (hy u) (hy v)) ?_
    rw [map_add, cycleClass_add ℤ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ (ha u))
      (isCycle_singularChainLinearEquivFinsupp_symm _ (ha v)), ← hu u, ← hu v]
  exact ⟨⟨⟨y, hadd⟩, map_intCast_smul (AddMonoidHom.mk' y hadd) ℤ ℤ⟩,
    fun b z hb hz => key _ b z hb hz rfl⟩

end Knot.GordonLitherland.BranchFrame
