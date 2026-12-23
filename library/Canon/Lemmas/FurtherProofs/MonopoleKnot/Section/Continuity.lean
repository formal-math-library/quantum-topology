/-
Functions of pairs that are continuous along smooth families are continuous.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Curves

/-!
# Continuity along smooth families

A sequence of pairs on a slice that converges in all Sobolev norms has a subsequence on a smooth
curve through the limit.  Therefore a function of the pairs that is continuous along smooth families
is continuous.

## Main result

* `FurtherProofs.MonopoleKnot.tendsto_of_continuous_comp`: functions of pairs are continuous.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [T2Space Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- **Functions of pairs which are continuous along smooth families** are continuous along sequences
which converge in all Sobolev norms. -/
theorem tendsto_of_continuous_comp (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {Z : Type*} [TopologicalSpace Z] {F : MonopoleFloer.Field Y → Z}
    (hF : ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z → (∀ t, (z t).2 ≠ 0) →
      Continuous fun t => F (z t)) {x : ℕ → MonopoleFloer.Field Y} {x₀ : MonopoleFloer.Field Y}
    (hx : ∀ n, IsSmoothField (x n)) (hx₀ : IsSmoothField x₀) (h0 : x₀.2 ≠ 0)
    (h : ∀ k, Tendsto (fun n => fieldNorm e k (x n - x₀)) atTop (𝓝 0)) :
    Tendsto (fun n => F (x n)) atTop (𝓝 (F x₀)) := by
  refine tendsto_of_continuousAt_smoothCurve he (S := fun f : Y → (Fin 3 → ℝ) × ℍ[ℝ] =>
    F (fun y => (f y).1, fun y => (f y).2)) (fun G hG hG0 => ?_)
    (fun n => (hx n).1.prodMk_space (hx n).2) (hx₀.1.prodMk_space hx₀.2) fun K _ k => ?_
  · -- near zero nothing changes if the curve is stopped before its spinors vanish
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    have hGy : Continuous fun t : ℝ => (G (t, y)).2 :=
      continuous_snd.comp (hG.continuous.comp (by fun_prop))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1
      (hGy.continuousAt.eventually_ne (x := 0) (by rw [hG0]; exact hy))
    let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
    have hφ : ContDiff ℝ ∞ fun t => φ t * t := φ.contDiff.mul contDiff_id
    have hφ' (t : ℝ) : φ t * t ∈ Metric.ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, norm_mul, Real.norm_of_nonneg φ.nonneg]
      rcases lt_or_ge ‖t‖ δ with ht | ht
      · exact (mul_le_of_le_one_left (norm_nonneg t) φ.le_one).trans_lt ht
      · rw [φ.zero_of_le_dist (by simpa using ht), zero_mul]
        exact hδ
    have hGφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞
        fun p : ℝ × Y => G (φ p.1 * p.1, p.2) :=
      hG.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    refine (hF (fun t => (fun y => (G (φ t * t, y)).1, fun y => (G (φ t * t, y)).2))
      ⟨(ContinuousLinearMap.fst ℝ _ _).contMDiff.comp hGφ,
        (ContinuousLinearMap.snd ℝ _ _).contMDiff.comp hGφ⟩ fun t ht =>
          hδ' _ (hφ' t) (congrFun ht y)).continuousAt.congr ?_
    filter_upwards [φ.eventuallyEq_one] with t ht
    simp only [ht, Pi.one_apply, one_mul]
  · obtain ⟨C, hC⟩ := exists_supSize_le_fieldNorm he k
    have h2 := ENNReal.tendsto_ofReal (h (k + 4))
    rw [ENNReal.ofReal_zero] at h2
    exact IsSupClose.mono (tendsto_zero_of_le_mul (ENNReal.coe_ne_top (r := C)) h2 (.of_forall
      fun n => (hC _ ⟨(hx n).1.sub hx₀.1, (hx n).2.sub hx₀.2⟩).1)) (subset_univ K)

end FurtherProofs.MonopoleKnot
