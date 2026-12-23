/-
The energy in coordinates of a connection against its energy on the manifold.
-/
import Canon.Lemmas.Gauge.ChartBridge.Density

/-!
# The energy in coordinates

On a compact part of a smooth chart the squared norm of the curvature in coordinates is at most a
multiple of the volume density times the energy density; so its integral over a coordinate ball
there is at most that multiple of the energy on the ball.

## Main results

* `Gauge.Compactness.exists_lintegral_covNormSq_le`: the bound of the integrals.
-/

open Set Metric MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator ENNReal NNReal
open Gauge.CurvatureEstimates

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.Compactness

open ChartBridge MatrixBundle

universe u w

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- **The energy in coordinates.**  On a closed ball in a smooth chart the integrals of the squared
curvature over coordinate balls are bounded by a fixed multiple of the energy there. -/
theorem exists_lintegral_covNormSq_le [MeasurableSpace M] [BorelSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
      (fun x : M => TangentSpace (𝓡 4) x))
    {e : OpenPartialHomeomorph M (Space 4)} (he : IsSmoothChart e) {R : ℝ}
    (hsub : closedBall 0 R ⊆ e.target) {σ : P.ι → M → Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : P.IsLocalGauge (e.source ∩ e ⁻¹' ball 0 R) σ) :
    ∃ K : ℝ≥0, ∀ A : P.Connection,
      AEMeasurable (A.curvatureDensity g) (Riemannian.volumeMeasure g) →
      ∀ (c : Space 4) (r : ℝ), closedBall c r ⊆ ball 0 R →
        ENNReal.ofReal (∫ z in ball c r,
            covNormSq su2Bracket (fun p y => su2Coord (coordGaugedForm A σ e p y)) 0 z) ≤
          K * ∫⁻ y in e.source ∩ e ⁻¹' closedBall c r,
            ENNReal.ofReal (A.curvatureDensity g y) ∂(Riemannian.volumeMeasure g) := by
  obtain ⟨C, hC0, hC⟩ := exists_covNormSq_le.{w} g he (isCompact_closedBall (0 : Space 4) R) hsub
  refine ⟨C.toNNReal, fun A hA c r hball => ?_⟩
  have hW : IsOpen (e.source ∩ e ⁻¹' ball 0 R) := e.isOpen_inter_preimage isOpen_ball
  have hct : closedBall c r ⊆ e.target := hball.trans (ball_subset_closedBall.trans hsub)
  set f : Space 4 → ℝ :=
    covNormSq su2Bracket (fun p y => su2Coord (coordGaugedForm A σ e p y)) 0
  set S := e.source ∩ e ⁻¹' closedBall c r
  have hS : MeasurableSet S := by
    have h : S = e.source \ (e.source ∩ e ⁻¹' (closedBall c r)ᶜ) := by
      ext y
      simp only [S, Set.mem_inter_iff, mem_preimage, mem_sdiff, mem_compl_iff]
      tauto
    rw [h]
    exact e.open_source.measurableSet.diff
      (e.isOpen_inter_preimage isClosed_closedBall.isOpen_compl).measurableSet
  set D : M → ℝ≥0∞ := fun y => ENNReal.ofReal (A.curvatureDensity g y)
  have hD : AEMeasurable (S.indicator D) (Riemannian.volumeMeasure g) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hA).indicator hS
  have hpt : ∀ z ∈ closedBall c r, ‖f z‖ₑ ≤ (C.toNNReal : ℝ≥0∞) *
      (ENNReal.ofReal √(gram g e z).det * S.indicator D (e.symm z)) := by
    intro z hz
    have hz' := hct hz
    have hzS : e.symm z ∈ S := ⟨e.map_target hz', by rw [mem_preimage, e.right_inv hz']; exact hz⟩
    rw [indicator_of_mem hzS, Real.enorm_eq_ofReal (covNormSq_nonneg _ _),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), Real.coe_toNNReal C hC0]
    refine ENNReal.ofReal_le_ofReal (hC P A _ σ hW hσ z (ball_subset_closedBall (hball hz))
      ⟨e.map_target hz', ?_⟩)
    rw [mem_preimage, e.right_inv hz']
    exact hball hz
  calc ENNReal.ofReal (∫ z in ball c r, f z)
      ≤ ‖∫ z in ball c r, f z‖ₑ := Real.ofReal_le_enorm _
    _ ≤ ∫⁻ z in ball c r, ‖f z‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z in closedBall c r, ‖f z‖ₑ := lintegral_mono_set ball_subset_closedBall
    _ ≤ ∫⁻ z in closedBall c r,
          (C.toNNReal : ℝ≥0∞) * (ENNReal.ofReal √(gram g e z).det * S.indicator D (e.symm z)) :=
        setLIntegral_mono' measurableSet_closedBall hpt
    _ ≤ (C.toNNReal : ℝ≥0∞) * ∫⁻ y in S, D y ∂(Riemannian.volumeMeasure g) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        gcongr
        refine (lintegral_mono_set hct).trans (le_of_eq ?_)
        rw [← setLIntegral_source g he hD, setLIntegral_indicator hS,
          inter_eq_self_of_subset_left inter_subset_left]

end Gauge.Compactness

end
