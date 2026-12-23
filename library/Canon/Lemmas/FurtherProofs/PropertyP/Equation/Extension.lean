/-
Differentiable extensions of maps defined on a dense subspace.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Differentiable extensions

A map on a dense subspace of a Banach space with linear derivatives, bounded and Lipschitz in the
norm of the space, extends to a differentiable map of the whole space.

For a family of maps which depends linearly on a parameter in a normed space `W`, apply this to the
maps with values in the operators on `W`.

## Main results

* `FurtherProofs.PropertyP.exists_differentiable_extension`: the extension and its estimates.
-/

open Filter Topology

namespace FurtherProofs.PropertyP

/-- A map which is uniformly continuous for the distance of the images under a map with dense range
extends continuously. -/
theorem exists_continuous_extension {X E Z : Type*} [PseudoMetricSpace E] [MetricSpace Z]
    [CompleteSpace Z] {e : X → E} (he : DenseRange e) {f : X → Z}
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ x y, dist (e x) (e y) < δ → dist (f x) (f y) < ε) :
    ∃ g : E → Z, Continuous g ∧ ∀ x, g (e x) = f x := by
  let := PseudoMetricSpace.induced e inferInstance
  have hunif : IsUniformInducing e := ⟨rfl⟩
  have hfu : UniformContinuous f := Metric.uniformContinuous_iff.2 fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    exact ⟨δ, hδ, fun x y hxy => h x y hxy⟩
  exact ⟨_, (uniformContinuous_uniformly_extend hunif he hfu).continuous,
    uniformly_extend_of_ind hunif he hfu⟩

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Differentiable extensions.**  Let `f` have the linear derivatives `f' x` on a dense subspace,
with bounded and Lipschitz derivatives and a quadratic remainder.  Then it extends to the whole
space, with the same estimates. -/
theorem exists_differentiable_extension {e : X →ₗ[ℝ] E} (he : DenseRange e) {f : X → F}
    {f' : X → X →ₗ[ℝ] F} {C : ℝ} (hC : 0 ≤ C) (h1 : ∀ x a, ‖f' x a‖ ≤ C * ‖e a‖)
    (h2 : ∀ x a, ‖f (x + a) - f x - f' x a‖ ≤ C * ‖e a‖ ^ 2)
    (h3 : ∀ x b a, ‖f' (x + b) a - f' x a‖ ≤ C * ‖e b‖ * ‖e a‖) :
    ∃ (g : E → F) (g' : E → E →L[ℝ] F), (∀ x, g (e x) = f x) ∧
      (∀ x a, g' (e x) (e a) = f' x a) ∧ (∀ x, HasFDerivAt g (g' x) x) ∧ (∀ x, ‖g' x‖ ≤ C) ∧
      (∀ x a, ‖g (x + a) - g x - g' x a‖ ≤ C * ‖a‖ ^ 2) ∧
      ∀ x y, ‖g' x - g' y‖ ≤ C * ‖x - y‖ := by
  set T : X → E →L[ℝ] F := fun x => (f' x).extendOfNorm e
  have hT : ∀ x a, T x (e a) = f' x a := fun x a =>
    LinearMap.extendOfNorm_eq he ⟨C, h1 x⟩ a
  have hT' : ∀ x y, ‖T x - T y‖ ≤ C * ‖e x - e y‖ := fun x y => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    refine he.induction_on w (isClosed_le (by fun_prop) (by fun_prop)) fun a => ?_
    have h4 := h3 y (x - y) a
    rw [add_sub_cancel, map_sub] at h4
    rwa [sub_apply, hT, hT]
  obtain ⟨g', hg'c, hg'⟩ := exists_continuous_extension he (f := T) fun ε hε => by
    refine ⟨ε / (C + 1), by positivity, fun x y hxy => ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    rw [lt_div_iff₀ (by positivity)] at hxy
    nlinarith [hT' x y, norm_nonneg (e x - e y)]
  obtain ⟨g, hgc, hg⟩ := exists_continuous_extension he (f := f) fun ε hε => by
    refine ⟨min 1 (ε / (2 * C + 1)), by positivity, fun x y hxy => ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    obtain ⟨h4, h5⟩ := lt_min_iff.1 hxy
    rw [lt_div_iff₀ (by positivity)] at h5
    have h6 := h2 y (x - y)
    have h7 := h1 y (x - y)
    rw [add_sub_cancel, map_sub e] at h6
    rw [map_sub e] at h7
    have h8 : ‖f x - f y‖ ≤ ‖f x - f y - (f' y) (x - y)‖ + ‖f' y (x - y)‖ := by
      simpa using norm_add_le (f x - f y - (f' y) (x - y)) (f' y (x - y))
    nlinarith [norm_nonneg (e x - e y), mul_nonneg hC (norm_nonneg (e x - e y))]
  have hquad : ∀ x a, ‖g (x + a) - g x - g' x a‖ ≤ C * ‖a‖ ^ 2 := fun x a => by
    refine he.induction_on₂ (p := fun x a => ‖g (x + a) - g x - g' x a‖ ≤ C * ‖a‖ ^ 2)
      (isClosed_le ?_ (by fun_prop)) (fun x a => ?_) x a
    · exact (((hgc.comp (continuous_fst.add continuous_snd)).sub (hgc.comp continuous_fst)).sub
        ((hg'c.comp continuous_fst).clm_apply continuous_snd)).norm
    · rw [← map_add, hg, hg, hg', hT]
      exact h2 x a
  refine ⟨g, g', hg, fun x a => by rw [hg', hT], fun x => ?_, fun x => ?_, hquad, fun x y => ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun a => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    simpa using hquad x a
  · refine he.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun a => ?_
    rw [hg']
    exact LinearMap.opNorm_extendOfNorm_le he hC (h1 a)
  · refine he.induction_on₂ (p := fun x y => ‖g' x - g' y‖ ≤ C * ‖x - y‖)
      (isClosed_le (by fun_prop) (by fun_prop)) (fun x y => ?_) x y
    rw [hg', hg']
    exact hT' x y

end FurtherProofs.PropertyP
