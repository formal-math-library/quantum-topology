/-
Radial homeomorphisms between the balls of two gauges.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Gauges and radial rescaling

A gauge is a continuous function of a normed space that is positively homogeneous and positive off
the origin; it need be neither convex nor even.  Rescaling along the rays carries the sublevels of
one gauge to those of another and fixes each point at which they agree.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsGauge`: gauges.

## Main results

* `FloerTheory.BorderedUniqueness.IsGauge.exists_homeomorph`: the rescaling.
* `FloerTheory.BorderedUniqueness.IsGauge.nonempty_homeomorph_closedBall`: the unit sublevel of a
  gauge is a closed ball.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous positively homogeneous function, positive off the origin. -/
structure IsGauge (N : E → ℝ) : Prop where
  /-- It is continuous. -/
  continuous : Continuous N
  /-- It is positively homogeneous. -/
  map_smul : ∀ r : ℝ, 0 ≤ r → ∀ x, N (r • x) = r * N x
  /-- It is positive off the origin. -/
  pos : ∀ x, x ≠ 0 → 0 < N x

/-- The norm is a gauge. -/
theorem isGauge_norm : IsGauge (norm : E → ℝ) where
  continuous := continuous_norm
  map_smul r hr x := by rw [norm_smul, Real.norm_of_nonneg hr]
  pos x hx := norm_pos_iff.2 hx

namespace IsGauge

variable {N M : E → ℝ}

theorem map_zero (hN : IsGauge N) : N 0 = 0 := by
  simpa using hN.map_smul 0 le_rfl 0

theorem nonneg (hN : IsGauge N) (x : E) : 0 ≤ N x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hN.map_zero]
  · exact (hN.pos x hx).le

/-- The second gauge of a rescaled point is the first gauge of the point. -/
theorem apply_rescale (hN : IsGauge N) (hM : IsGauge M) (x : E) :
    M ((N x / M x) • x) = N x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hN.map_zero, hM.map_zero]
  · rw [hM.map_smul _ (div_nonneg (hN.nonneg x) (hM.nonneg x)),
      div_mul_cancel₀ _ (hM.pos x hx).ne']

/-- The rescaling by the inverse ratio undoes it. -/
theorem rescale_rescale (hN : IsGauge N) (hM : IsGauge M) (x : E) :
    (M ((N x / M x) • x) / N ((N x / M x) • x)) • ((N x / M x) • x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [hN.apply_rescale hM, hN.map_smul _ (div_nonneg (hN.nonneg x) (hM.nonneg x)), smul_smul]
    have h1 := (hN.pos x hx).ne'
    have h2 := (hM.pos x hx).ne'
    rw [show N x / (N x / M x * N x) * (N x / M x) = 1 by field_simp, one_smul]

variable [FiniteDimensional ℝ E]

/-- The rescaling is continuous. -/
theorem continuous_rescale (hN : IsGauge N) (hM : IsGauge M) :
    Continuous fun x => (N x / M x) • x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  swap
  · exact (hN.continuous.continuousAt.div hM.continuous.continuousAt
      (hM.pos x hx).ne').smul continuousAt_id
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hs : ∀ y ∈ sphere (0 : E) 1, y ≠ 0 := fun y hy => ne_zero_of_mem_unit_sphere ⟨y, hy⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (f := fun y => N y / M y) (hN.continuous.continuousOn.div hM.continuous.continuousOn
      fun y hy => (hM.pos y (hs y hy)).ne')
  have hb : ∀ y : E, ‖(N y / M y) • y‖ ≤ |C| * ‖y‖ := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hn := norm_pos_iff.2 hy
    have h := hC (‖y‖⁻¹ • y) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    rw [hN.map_smul _ (by positivity), hM.map_smul _ (by positivity),
      mul_div_mul_left _ _ (inv_ne_zero hn.ne')] at h
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self C)) (norm_nonneg y)
  rw [ContinuousAt, smul_zero]
  refine squeeze_zero_norm hb ?_
  simpa using (tendsto_norm_zero (E := E)).const_mul |C|

/-- **The rescaling is a homeomorphism.** -/
theorem exists_homeomorph (hN : IsGauge N) (hM : IsGauge M) :
    ∃ G : E ≃ₜ E, ∀ x, G x = (N x / M x) • x :=
  ⟨{ toFun := fun x => (N x / M x) • x
     invFun := fun x => (M x / N x) • x
     left_inv := hN.rescale_rescale hM
     right_inv := hM.rescale_rescale hN
     continuous_toFun := hN.continuous_rescale hM
     continuous_invFun := hM.continuous_rescale hN }, fun _ => rfl⟩

/-- **The unit sublevel of a gauge is a closed ball.** -/
theorem nonempty_homeomorph_closedBall (hN : IsGauge N) :
    Nonempty ({x | N x ≤ 1} ≃ₜ closedBall (0 : E) 1) := by
  obtain ⟨G, hG⟩ := hN.exists_homeomorph isGauge_norm
  refine ⟨G.sets (Set.ext fun x => ?_)⟩
  rw [mem_preimage, mem_closedBall_zero_iff, hG, hN.apply_rescale isGauge_norm]
  rfl

end IsGauge

end FloerTheory.BorderedUniqueness

end
