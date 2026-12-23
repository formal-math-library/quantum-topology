/-
The values of sections at a point depend continuously on the point.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation

/-!
# Continuous evaluation

The value of a section at a point is a continuous linear function of the section, and depends on the
point continuously in the operator norm.

## Main results

* `ScaledHalfPlane.exists_continuous_evaluation`
-/

open MeasureTheory Set Filter Topology
open KnotContact (upperHalf)

namespace ScaledHalfPlane

/-- A criterion for continuity in the operator norm. -/
theorem continuousWithinAt_of_norm_sub_le {α V W : Type*} [TopologicalSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {E : α → W →L[ℝ] V} {s : Set α} {z : α} {b : α → ℝ} (hb : ∀ z', 0 ≤ b z')
    (hb0 : Tendsto b (𝓝[s] z) (𝓝 0))
    (h : ∀ᶠ z' in 𝓝[s] z, ∀ ξ, ‖E z' ξ - E z ξ‖ ≤ b z' * ‖ξ‖) : ContinuousWithinAt E s z :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (h.mono fun z' hz' => ContinuousLinearMap.opNorm_le_bound _ (hb z') hz') hb0)

/-- **The values of sections** as continuous linear maps that depend continuously on the point. -/
theorem exists_continuous_evaluation (d N : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Finset ℂ) (w : ℂ → ℝ), IsMarking X → X.card ≤ N → IsWeight X M w →
      ∀ F : ℝ → Submodule ℝ (Fin d → ℂ), ∃ E : ℂ → sections X w F →L[ℝ] Fin d → ℂ,
        ContinuousOn E (upperHalf \ X) ∧ (∀ z ∈ upperHalf \ X, w z * ‖E z‖ ≤ C) ∧
        ∀ ξ : sections X w F, (fun z => (ξ.1 z).1) =ᵐ[area X w] (fun z => E z ξ) ∧
          ∀ v : ℂ → Fin d → ℂ, ContinuousOn v (upperHalf \ X) →
            (fun z => (ξ.1 z).1) =ᵐ[area X w] v → ∀ z ∈ upperHalf \ X, E z ξ = v z := by
  obtain ⟨C, hC, hev⟩ := exists_evaluation d N M
  obtain ⟨C', hC', hrep⟩ := exists_representative d N M
  refine ⟨C, hC, fun X w hX hN hw F => ?_⟩
  choose! E hE hE' using hev X w hX hN hw F
  refine ⟨E, fun z hz => ?_, hE, fun ξ => ⟨?_, fun v hv hξ z hz => hE' z hz ξ v hv hξ⟩⟩
  swap
  · obtain ⟨v, hv, -, hξ, -⟩ := hrep X w hX hN hw F ξ
    filter_upwards [hξ, ae_mem_area X w] with z h1 h2
    rw [h1, hE' z h2 ξ v hv hξ]
  have hwz := hw.pos z hz
  have hsz := scale_pos hX.1 hz.2
  refine continuousWithinAt_of_norm_sub_le (b := fun z' => C' * √(‖z' - z‖ / scale X z) / w z)
    (fun z' => by positivity) ?_ ?_
  · have h : Continuous fun z' => C' * √(‖z' - z‖ / scale X z) / w z := by fun_prop
    simpa using (h.tendsto z).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds z (by positivity : 0 < scale X z / 4))] with z' hz' hzz' ξ
    obtain ⟨v, hv, -, hξ, -, hH, -⟩ := hrep X w hX hN hw F ξ
    rw [hE' z' hz' ξ v hv hξ, hE' z hz ξ v hv hξ, div_mul_eq_mul_div, le_div_iff₀ hwz, mul_comm]
    exact hH z hz z' hz'.1 (mem_closedBall_iff_norm.1 hzz')

end ScaledHalfPlane
