/-
The size of the term of the parallel circles in a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.RotationAxis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubePotential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeVolume

/-!
# The size of the term of the parallel circles

The term of the parallel circles in a flat tube is bounded and vanishes off a shell, so it is small
in a thin tube.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.integral_norm_circleTerm_sq_le`
-/

open scoped Manifold ContDiff Quaternion Laplacian
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R r C : ℝ}
  (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- The term is bounded, and it vanishes off the shell. -/
theorem norm_circleTerm_le (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r) (hA : F.IsConnection A)
    (hC : ∀ y, |Δ (tubePotential R) y| ≤ C) (x : M) :
    ‖U.circleTerm F R r A x‖ ≤ (U.shell R).indicator (fun _ => C) x := by
  rw [circleTerm, MetricBundle.ofGauge]
  by_cases hx : x ∈ U.shell R
  · rw [indicator_of_mem hx, indicator_of_mem hx, LinearIsometryEquiv.norm_map]
    obtain ⟨v, hv, rfl⟩ := hx
    have h := norm_rotationAxis_le
      (U.norm_holonomy (v := v) ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩ hA) hr
    refine (PiLp.norm_single 2 (fun _ : Fin 4 => ℍ[ℝ]) 1 _).trans_le ?_
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (hC _)
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]

variable [FiniteDimensional ℝ E] [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

omit [CompleteSpace E] in
/-- The volume of the shell. -/
theorem measureReal_shell_le (hℓ : 0 < ℓ) (hc : 0 < c) (hR0 : 0 < R) (hσ : σ < R / 2)
    (hR : R < ρ) : T.volume.real (U.shell R) ≤
      c ^ 4 * (ℓ * (R ^ 3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  have h1 := U.setLIntegral_shell hℓ hc hσ hR fun _ => 1
  rw [setLIntegral_one, setLIntegral_one] at h1
  have h2 : volume {v : ℝ × EuclideanSpace ℝ (Fin 3) |
        v.1 ∈ Ico 0 ℓ ∧ R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R} ≤
      volume (Ico 0 ℓ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    measure_mono fun v hv => ⟨hv.1, mem_closedBall_zero_iff.2 hv.2.2⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
    Measure.addHaar_closedBall _ _ hR0.le, finrank_euclideanSpace_fin] at h2
  rw [Measure.real, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ?_ h2).trans_eq ?_) (by positivity)
  · exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)).ne
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ.le,
      ENNReal.toReal_ofReal (by positivity), Measure.real]

/-- **The term is small in a thin tube.** -/
theorem integral_norm_circleTerm_sq_le [BoundarylessManifold I M] (hℓ : 0 < ℓ) (hc : 0 < c)
    (hR0 : 0 < R) (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r) (hA : F.IsConnection A)
    (hC : ∀ y, |Δ (tubePotential R) y| ≤ C) : ∫ x, ‖U.circleTerm F R r A x‖ ^ 2 ∂T.volume ≤ C ^ 2 *
      (c ^ 4 * (ℓ * (R ^ 3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))) := by
  have hs : IsCompact (U.shell R) := U.isCompact_shell hℓ hσ hR
  have hi : Integrable ((U.shell R).indicator fun _ => C ^ 2) T.volume :=
    (integrable_indicator_iff hs.measurableSet).2 (integrableOn_const hs.measure_lt_top.ne)
  refine (integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) hi
    (.of_forall fun x => ?_)).trans ?_
  · have h := pow_le_pow_left₀ (norm_nonneg _) (U.norm_circleTerm_le hσ hR hr hA hC x) 2
    by_cases hx : x ∈ U.shell R
    · rwa [indicator_of_mem hx] at h ⊢
    · rw [indicator_of_notMem hx] at h ⊢
      exact h.trans_eq (zero_pow two_ne_zero)
  · rw [integral_indicator_const _ hs.measurableSet, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (U.measureReal_shell_le hℓ hc hR0 hσ hR) (sq_nonneg C)

end FurtherProofs.InstantonKnot.FlatTube
