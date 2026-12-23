/-
Functions given in a chart.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve

/-!
# Functions given in a chart

Differentials of functions read in a chart, and functions of the coordinates with support in a
ball inside the target, extended by zero.

## Main results

* `HandleCalculus.Trisect.differential_eq_fderiv_of_chart`: the differential in the chart.
* `HandleCalculus.Trisect.differential_ne_zero_chart`: it is not zero if that in the chart is not.
* `HandleCalculus.Trisect.contMDiff_chartExtend`: extension by zero.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {ψ : OpenPartialHomeomorph M (Space 3)}
  (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {F : M → ℝ} {u : Space 3 → ℝ} {x : M}
include hψ

omit [IsManifold (𝓡 4) ∞ M] in
/-- The differential of a function read in a chart. -/
theorem differential_eq_fderiv_of_chart (hx : x ∈ ψ.source) (hu : DifferentiableAt ℝ u (ψ x))
    (he : F =ᶠ[𝓝 x] u ∘ ψ) (v : EuclideanSpace ℝ (Fin 4)) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) F x v = fderiv ℝ u (ψ x) (differential (𝓡 4) (𝓡 4) ψ x v) := by
  have h := mfderiv_comp (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓘(ℝ, ℝ)) x hu.mdifferentiableAt
    ((contMDiffAt_of_mem_maximalAtlas hψ hx).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun (he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))) v).trans
    (congrArg (fun L => L v) h)

omit [IsManifold (𝓡 4) ∞ M] in
/-- A function whose reading in a chart has a differential other than zero has one. -/
theorem differential_ne_zero_chart (hx : x ∈ ψ.source) (hu : DifferentiableAt ℝ u (ψ x))
    (he : F =ᶠ[𝓝 x] u ∘ ψ) (hne : fderiv ℝ u (ψ x) ≠ 0) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) F x ≠ 0 := fun e => hne <| ContinuousLinearMap.ext fun w => by
  have hw : differential (𝓡 4) (𝓡 4) ψ x (differential (𝓡 4) (𝓡 4) ψ.symm (ψ x) w) = w := by
    have := congrArg (fun L => L w)
      ((MorseDynamics.mdifferentiable_chart hψ).comp_symm_deriv (ψ.map_source hx))
    rwa [ψ.left_inv hx] at this
  rw [← hw, ← differential_eq_fderiv_of_chart hψ hx hu he, e]
  rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- A function of the coordinates with support in a ball in the target, extended by zero, is
smooth. -/
theorem contMDiff_chartExtend [T2Space M] (hu : ContDiff ℝ ∞ u) {R : ℝ}
    (hR : closedBall 0 R ⊆ ψ.target) (h0 : ∀ y, R < ‖y‖ → u y = 0) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ψ.source.indicator (u ∘ ψ)) := by
  have h := contMDiff_indicator_chart hψ (X := fun q => u q.2) (hu.comp contDiff_snd).contDiffOn
    (isCompact_closedBall 0 R) hR fun _ p _ hp => h0 p (by simpa using hp)
  exact h.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

end HandleCalculus.Trisect

end
