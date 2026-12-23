/-
Composition with a function of class `C^n` on spaces of continuous functions.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Composition on spaces of continuous functions

Let `c` be a function of class `C^n` between normed spaces.  Then the composition with `c` is of
class `C^n` on the continuous functions on a compact space.  So the integral of `c (u t)` over `t`
is a function of class `C^n` of the continuous function `u`.

## Main results

* `FurtherProofs.InstantonKnot.contDiff_comp_continuousMap`: the composition.
* `FurtherProofs.InstantonKnot.contDiff_integral_comp`: the integral.
-/

open scoped ContDiff
open Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

universe u

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {X F : Type u} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (K X F) in
/-- A continuous function with values in the linear maps acts on continuous functions. -/
private def pointwise : C(K, X →L[ℝ] F) →L[ℝ] C(K, X) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun (φ : C(K, X →L[ℝ] F)) (u : C(K, X)) => (⟨fun t => φ t (u t), by fun_prop⟩ : C(K, F)))
    (fun φ ψ u => by ext; simp) (fun r φ u => by ext; simp) (fun φ u v => by ext; simp)
    fun r φ u => by ext; simp) 1 fun φ u => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
      rw [one_mul]
      exact (φ t).le_of_opNorm_le_of_le (φ.norm_coe_le_norm t) (u.norm_coe_le_norm t)

private theorem hasFDerivAt_comp_continuousMap {c : X → F} (hc : ContDiff ℝ 1 c) (u : C(K, X)) :
    HasFDerivAt (fun v : C(K, X) => (⟨c, hc.continuous⟩ : C(X, F)).comp v)
      (pointwise K X F ((⟨fderiv ℝ c, hc.continuous_fderiv one_ne_zero⟩ : C(X, X →L[ℝ] F)).comp u))
        u := by
  set g : C(X, X →L[ℝ] F) := ⟨fderiv ℝ c, hc.continuous_fderiv one_ne_zero⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (Metric.continuousAt_iff (f := fun v : C(K, X) => g.comp v) (a := u)).1
    (ContinuousMap.continuous_postcomp g).continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  have h1 : ∀ x ∈ Metric.ball (u t) δ, ‖fderiv ℝ c x - fderiv ℝ c (u t)‖ ≤ ε := fun x hx => by
    have h2 : dist (u + .const K (x - u t)) u < δ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => le_rfl)
        (mem_ball_iff_norm.1 hx)
    have h3 := (ContinuousMap.dist_apply_le_dist t).trans (h h2).le
    simpa [g, dist_eq_norm] using h3
  have h2 := (convex_ball (u t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x _ => (hc.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) h1
    (Metric.mem_ball_self hδ) ((ContinuousMap.dist_apply_le_dist t).trans_lt hv)
  exact h2.trans (mul_le_mul_of_nonneg_left ((v - u).norm_coe_le_norm t) hε.le)

/-- **Composition with a function of class `C^n`** is of class `C^n` on the continuous functions. -/
theorem contDiff_comp_continuousMap (n : ℕ) {c : X → F} (hc : ContDiff ℝ n c) :
    ContDiff ℝ n fun u : C(K, X) => (⟨c, hc.continuous⟩ : C(X, F)).comp u := by
  induction n generalizing F with
  | zero => exact contDiff_zero.2 (ContinuousMap.continuous_postcomp _)
  | succ n ih =>
    have h1 : ContDiff ℝ 1 c := hc.of_le (by simp)
    have h2 : ContDiff ℝ n (fderiv ℝ c) := hc.fderiv_right (by simp)
    exact_mod_cast contDiff_succ_iff_hasFDerivAt.2
      ⟨_, (pointwise K X F).contDiff.comp (ih h2), hasFDerivAt_comp_continuousMap h1⟩

/-- **Integrals of functions of class `C^n`** of the values of a continuous function. -/
theorem contDiff_integral_comp [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] {n : ℕ} {c : X → F} (hc : ContDiff ℝ n c) :
    ContDiff ℝ n fun u : C(K, X) => ∫ t, c (u t) ∂μ := by
  have hi (φ : C(K, F)) : Integrable φ μ :=
    φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let L : C(K, F) →L[ℝ] F := LinearMap.mkContinuous
    ⟨⟨fun φ => ∫ t, φ t ∂μ, fun φ ψ => integral_add (hi φ) (hi ψ)⟩, fun r φ => integral_smul r φ⟩
    (μ.real Set.univ) fun φ => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ φ.norm_coe_le_norm)
  exact L.contDiff.comp (contDiff_comp_continuousMap n hc)

end FurtherProofs.InstantonKnot
