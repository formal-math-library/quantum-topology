/-
Bounded weak solutions on the cylinder over smooth pairs are smooth paths of pairs.
-/
import Canon.InstantonFloer.Framing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FieldPath
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SmoothKernel.Core
import Canon.Lemmas.SpectralFlow.RegularScale.Completion
import Canon.Lemmas.SpectralFlow.RegularScale.RegularSolutions

/-!
# Smooth vectors in the completion

* `FarTopology.InstantonClosed.Cylinder.toCompletion`: the smooth vectors in the completion,
  linearly.
* `FarTopology.InstantonClosed.Cylinder.toCompletion_apply`: the values.
* `FarTopology.InstantonClosed.Cylinder.inner_inclusion`: the inclusion of the orders is symmetric.
* `FarTopology.InstantonClosed.Cylinder.inner_inclusion_pow`: the inclusion of `n` orders is
  symmetric.
* `FarTopology.InstantonClosed.Cylinder.exists_scaleBasis`: an eigenbasis of the operator, in which
  the inclusion of the orders is diagonal.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Scale

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The smooth vectors in the completion, linearly. -/
def toCompletion : S →ₗ[ℝ] Completion S :=
  (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap

/-- The values. -/
@[simp]
theorem toCompletion_apply (s : S) : toCompletion s = (s : Completion S) := rfl

variable {T : End ℝ S} (hT : SolvableOperator T)

include hT

/-- The inclusion of the orders is symmetric. -/
theorem inner_inclusion (x y : Completion S) : ⟪hT.inclusion x, y⟫ = ⟪x, hT.inclusion y⟫ := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x y => simp only [SolvableOperator.inclusion_coe, Completion.inner_coe,
      SolvableOperator.inner_shiftEquiv_symm]

/-- The inclusion of `n` orders is symmetric. -/
theorem inner_inclusion_pow (n : ℕ) (x y : Completion S) :
    ⟪(hT.inclusion ^ n) x, y⟫ = ⟪x, (hT.inclusion ^ n) y⟫ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    nth_rewrite 1 [pow_succ']
    rw [mul_apply_eq_comp, inner_inclusion hT, ih, pow_succ, mul_apply_eq_comp]

/-- An eigenbasis of the operator, in which the inclusion of the orders is diagonal. -/
theorem exists_scaleBasis : ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion S)) (ev : ι → S)
    (lam : ι → ℝ), (∀ k, (ev k : Completion S) = b k) ∧ (∀ k, T (ev k) = lam k • ev k) ∧
      (∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) ∧
      ∀ k x, ⟪b k, hT.inclusion x⟫ = (lam k - hT.shiftConst)⁻¹ * ⟪b k, x⟫ := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin⟩ := exists_eigenBasis hT.toRegularOperator
  refine ⟨ι, b, ev, lam, hb, heig, hfin, fun k x => ?_⟩
  set c := hT.shiftConst
  have hA : hT.shiftEquiv (ev k) = (lam k - c) • ev k := by
    rw [SolvableOperator.shiftEquiv_apply, heig, sub_smul]
  have hne : lam k - c ≠ 0 := fun h0 => b.orthonormal.ne_zero k (by
    rw [h0, zero_smul] at hA
    rw [← hb, show ev k = 0 from hT.shiftEquiv.injective (hA.trans (map_zero _).symm)]
    rfl)
  rw [← inner_inclusion hT, ← hb, SolvableOperator.inclusion_coe,
    show hT.shiftEquiv.symm (ev k) = (lam k - c)⁻¹ • ev k from hT.shiftEquiv.injective (by
      rw [LinearEquiv.apply_symm_apply, map_smul, hA, smul_smul, inv_mul_cancel₀ hne, one_smul]),
    Completion.coe_smul, real_inner_smul_left]

end Scale

end FarTopology.InstantonClosed.Cylinder
