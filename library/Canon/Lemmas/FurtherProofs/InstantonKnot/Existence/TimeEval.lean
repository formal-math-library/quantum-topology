/-
Cylinder functions along paths of connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.DiscVariation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TimeTransport
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# Cylinder functions along paths of connections

Along a smooth path of connections the values of a cylinder function depend continuously on the
time, and its derivatives in the directions of a smooth path of one-forms are measurable.

## Main results

* `FurtherProofs.InstantonKnot.continuous_eval`: the values.
* `FurtherProofs.InstantonKnot.measurable_deriv_eval`: the derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  (D : CylinderData M) {A w : ℝ → Form M}

/-- Cylinder functions depend continuously on the time along smooth paths of connections. -/
theorem continuous_eval (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) :
    Continuous fun t => D.eval e (A t) := by
  simp only [fun t => D.eval_eq_loopHolonomy e 0 (hA' t),
    fun t y => (loopHolonomy_eq e D (hA' t) (hA' t) y).1]
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin D.l → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    D.contDiff_h.continuous.continuousOn
  have hc (j : Fin D.l) (y : EuclideanSpace ℝ (Fin 2)) :
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun τ => D.q j τ y :=
    (D.contMDiff_q j).comp (contDiff_id.prodMk contDiff_const).contMDiff
  refine continuous_of_dominated (bound := fun y => K * ‖D.μ y‖) (fun t => ?_)
    (fun t => .of_forall fun y => ?_) ?_ (.of_forall fun y => ?_)
  · exact ((D.contDiff_h.continuous.comp (continuous_discData e D (hA' t) (hA' t)).fst).mul
      D.contDiff_μ.continuous).aestronglyMeasurable
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (hK _ ?_) (norm_nonneg _)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => (norm_curveTransport e (hc j y) (hA' t) _).le
  · exact (Integrable.of_integral_ne_zero (D.integral_μ ▸ one_ne_zero)).norm.const_mul K
  · refine (D.contDiff_h.continuous.comp (continuous_pi fun j => ?_)).mul continuous_const
    exact (contDiff_curveTransport_time e (hc j y) hA' hA).continuous.comp
      (f := fun t : ℝ => ((2 * Real.pi : ℝ), t)) (by fun_prop)

/-- The derivatives of a cylinder function along a path of lines are measurable in the time. -/
theorem measurable_deriv_eval (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    (hw : IsSmoothPath w) (hw' : ∀ t, IsConnection (w t)) :
    Measurable fun t => deriv (fun s : ℝ => D.eval e (A t + s • w t)) 0 := by
  have h1 (s : ℝ) : Continuous fun t => D.eval e (A t + s • w t) :=
    continuous_eval e D (fun a => (hA a).add ((contDiff_const_smul s).comp_contMDiff (hw a)))
      fun t => (hA' t).add ((hw' t).smul s)
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) t => (1 / ((n : ℝ) + 1))⁻¹ •
    (D.eval e (A t + (0 + 1 / ((n : ℝ) + 1)) • w t) - D.eval e (A t + (0 : ℝ) • w t)))
    (fun n => ?_) (tendsto_pi_nhds.2 fun t => ?_)
  · have h2 := h1 (0 + 1 / ((n : ℝ) + 1))
    have h3 := h1 0
    exact Continuous.measurable (by fun_prop)
  · exact (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_eval_discVariation e D (hA' t)
      (hw' t)).differentiableAt.hasDerivAt).comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n =>
          one_div_ne_zero n.cast_add_one_ne_zero⟩)

end FurtherProofs.InstantonKnot
