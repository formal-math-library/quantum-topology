/-
The velocity of a trajectory solves the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.VelocityOrder

/-!
# The velocity of a trajectory

The velocity of a trajectory of the perturbed Chern-Simons function is a solution of the linearised
equation with gauge fixing on the cylinder.  It decays exponentially with all its derivatives.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.isVariation_velocity`.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [SecondCountableTopology N] [T2Space N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The velocity of a trajectory** is a decaying solution of the linearised equation. -/
theorem IsTrajectory.isVariation_velocity (h : S.IsTrajectory X Y a) (hE : finrank ℝ E = 3) :
    S.IsVariation (pathForm a) (pathForm (pathVelocity a)) := by
  have hv := h.isFlowLine.isConnectionPath.velocity
  refine ⟨hv.isConnection_pathForm, fun p => ?_, ?_⟩
  · rw [line_deriv]
    refine (congrArg (· + _) (h.isFlowLine.deformation_velocity Filter.univ_mem p.2)).trans ?_
    refine PiLp.ext (Fin.cases (add_zero _) fun i => neg_add_cancel _)
  · obtain ⟨δ, hδ, C, hC⟩ := h.exists_velocity_le
    refine ⟨δ, hδ, fun m => ?_⟩
    have key {ε : ℝ} (hε : |ε| = 1) : ∃ D : ℝ≥0, ∀ p : ℝ × N, 0 ≤ ε * p.1 →
        F.cylinder.forms.orderSize m (pathForm (pathVelocity a)) p ≤
          D * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
      have h0 {t : ℝ} (ht : 0 ≤ ε * t) : ε * t = |t| := by
        rw [← abs_of_nonneg ht, abs_mul, hε, one_mul]
      obtain ⟨D, hD⟩ := ((h.isFlowLine.mono (subset_univ {t | 0 < ε * t})).expDecays_velocity hE hδ
        hε (fun t ht x => (hC t x).trans_eq (by rw [h0 (le_of_lt ht)])) m).exists_orderSize_le
          hv.isSmooth hε
      exact ⟨D, fun p hp => (F.toMetricBundle.isParallel_headForm.orderSize_le
        (fun v => (norm_headForm v).le) m hv.isSmooth p).trans ((hD p hp).trans_eq (by rw [h0 hp]))⟩
    obtain ⟨D, hD⟩ := key (ε := 1) abs_one
    obtain ⟨D', hD'⟩ := key (ε := -1) (by simp)
    refine ⟨max D D', fun p => ?_⟩
    rcases le_total 0 p.1 with hp | hp
    · exact (hD p (by rwa [one_mul])).trans
        (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) le_rfl)
    · exact (hD' p (by linarith)).trans
        (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) le_rfl)

end FurtherProofs.InstantonKnot.SliceTerm
