/-
The value of sections of the half plane with marked points, as a function of the point.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation

/-!
# The value as a function of the point

## Main results

* `ScaledHalfPlane.exists_continuousOn_evaluation`: the value of sections at a point depends
  continuously on the point, in the norm of linear functions.
-/

open MeasureTheory Set Filter Topology
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

/-- **The values** of sections depend continuously on the point, in the norm of linear functions. -/
theorem exists_continuousOn_evaluation {d : ℕ} {X : Finset ℂ} {M : ℝ} {w : ℂ → ℝ} (hX : IsMarking X)
    (hw : IsWeight X M w) (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    ∃ E : ℂ → sections X w F →L[ℝ] Fin d → ℂ, ContinuousOn E (upperHalf \ X) ∧
      ∀ z ∈ upperHalf \ X, ∀ (ξ : sections X w F) (v : ℂ → Fin d → ℂ),
        ContinuousOn v (upperHalf \ X) → (fun z => (ξ.1 z).1) =ᵐ[area X w] v → E z ξ = v z := by
  obtain ⟨_, -, hev⟩ := exists_evaluation d X.card M
  obtain ⟨C, hC, hrep⟩ := exists_representative d X.card M
  choose! E _ hE using hev X w hX le_rfl hw F
  refine ⟨E, fun z hz => ?_, hE⟩
  have hs := scale_pos hX.1 hz.2
  have hwz := hw.pos z hz
  have h1 : ∀ᶠ z' in 𝓝[upperHalf \ X] z, ‖E z' - E z‖ ≤ C * √(‖z' - z‖ / scale X z) / w z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds z (show 0 < scale X z / 4 by positivity))] with z' hz' hzz'
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
    obtain ⟨v, hv, -, hξv, -, h2, -⟩ := hrep X w hX le_rfl hw F ξ
    rw [sub_apply, hE z' hz' ξ v hv hξv, hE z hz ξ v hv hξv, div_mul_eq_mul_div, le_div_iff₀' hwz]
    exact h2 z hz z' hz'.1 (mem_closedBall_iff_norm.1 hzz')
  have h2 : Continuous fun z' : ℂ => C * √(‖z' - z‖ / scale X z) / w z := by fun_prop
  have h3 : Tendsto (fun z' => ‖E z' - E z‖) (𝓝[upperHalf \ X] z) (𝓝 0) :=
    squeeze_zero' (.of_forall fun y => norm_nonneg (E y - E z)) h1 (by
      simpa using (h2.tendsto z).mono_left (nhdsWithin_le_nhds (s := upperHalf \ X)))
  exact (tendsto_iff_norm_sub_tendsto_zero (f := E) (b := E z)).2 h3

end ScaledHalfPlane

end
