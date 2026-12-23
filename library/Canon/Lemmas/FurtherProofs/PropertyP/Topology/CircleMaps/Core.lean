/-
Maps to the circle up to homotopy, and the Euler characteristic of their fibres.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# Smooth maps to the circle

* `FurtherProofs.PropertyP.IsCircleMap`: a smooth map to the circle.
-/

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

open Set Filter Function Topology Complex AlgebraicTopology
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E E' : N → ℂ}

/-- A smooth map to the circle. -/
structure IsCircleMap (E : N → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E
  norm_eq_one : ∀ x, ‖E x‖ = 1

namespace IsCircleMap

theorem mul (h : IsCircleMap E) (h' : IsCircleMap E') : IsCircleMap fun x => E x * E' x :=
  ⟨(contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2).contMDiff.comp
    (h.contMDiff.prodMk_space h'.contMDiff),
    fun x => by rw [norm_mul, h.norm_eq_one, h'.norm_eq_one, one_mul]⟩

theorem exp {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    IsCircleMap fun x => exp (f x * I) :=
  ⟨(contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)).contMDiff.comp hf,
    fun _ => norm_exp_ofReal_mul_I _⟩

end IsCircleMap

end FurtherProofs.PropertyP
