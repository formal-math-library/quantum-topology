/-
Lemmas of `Surgery`, with lighter imports.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.Cancel

/-!
# Good sides after surgery

The lemmas of `HandleCalculus.Proofs.GoodSide.Surgery` that the proofs of the Floer groups use.

## Main results

* `HandleCalculus.isLowCritical_comp_iff'`
-/

noncomputable section

open Set Filter Function Metric Real

open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M'] {m : ℕ}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- A local diffeomorphism keeps and reflects the low critical points. -/
theorem isLowCritical_comp_iff' {Ψ : M' → M} {y : M'}
    (hΨ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    IsLowCritical (f ∘ Ψ) y ↔ IsLowCritical f (Ψ y) := by
  have hiff := MorseTransfer.isCriticalPoint_comp_iff hΨ
    (hf.mdifferentiableAt (by simp) (x := Ψ y))
  have hH := fun hc => MorseTransfer.chartHessian_comp hΨ
    BoundarylessManifold.isInteriorPoint
    ((hf (Ψ y)).of_le (WithTop.coe_le_coe.2 le_top)) hc
  let e := hΨ.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv (𝓡 3) (𝓡 3) Ψ y v := fun v =>
    DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hΨ (by simp)) v
  constructor
  · rintro ⟨hc, L, hL⟩
    refine ⟨hiff.1 hc, e.toContinuousLinearMap.comp L, fun v hv => ?_⟩
    have h := hL v hv
    rw [hH (hiff.1 hc)] at h
    exact (congrArg₂ (fun a b : E3 => chartHessian (𝓡 3) f (Ψ y) a b) (he (L v)) (he (L v))) ▸ h
  · rintro ⟨hc, L, hL⟩
    refine ⟨hiff.2 hc, e.symm.toContinuousLinearMap.comp L, fun v hv => ?_⟩
    rw [hH hc]
    refine (hL v hv).trans_eq ?_
    have h := (he (e.symm (L v))).symm.trans (e.apply_symm_apply (L v))
    exact (congrArg₂ (fun a b : E3 => chartHessian (𝓡 3) f (Ψ y) a b) h h).symm

end HandleCalculus

end
