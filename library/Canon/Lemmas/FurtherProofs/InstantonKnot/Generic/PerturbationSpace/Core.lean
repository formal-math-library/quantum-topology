/-
First lemmas: spaces of perturbations.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Spaces of perturbations: first lemmas
-/

open scoped ENNReal NNReal Topology
open Set   Filter

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The space of summable sequences has a countable basis. -/
instance : SecondCountableTopology (lp (fun _ : ℕ => ℝ) 1) := by
  have h1 : TopologicalSpace.IsSeparable
      (range fun i : ℕ => lp.single (E := fun _ : ℕ => ℝ) 1 i (1 : ℝ)) :=
    (countable_range _).isSeparable
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 1) := by
    refine TopologicalSpace.isSeparable_univ_iff.1 ((h1.span (R := ℝ)).closure.mono fun w _ => ?_)
    refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.one_ne_top w) (.of_forall fun s =>
      Submodule.sum_mem _ fun i _ => ?_)
    have h2 : lp.single (E := fun _ : ℕ => ℝ) 1 i (w i) =
        w i • lp.single (E := fun _ : ℕ => ℝ) 1 i (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact UniformSpace.secondCountable_of_separable _

end FurtherProofs.InstantonKnot
