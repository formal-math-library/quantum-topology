/-
The conditions on a fan concern a neighbourhood of each point only.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanTurn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fans near a point

The conditions on the discs of a fan and on its arrival at the surface are stated with smooth curves
in the surface. A curve can be run through slowly, so that it stays in a neighbourhood, and so these
conditions concern the surface near the point only.

## Main results

* `exists_slowCurve`: a curve run through slowly.
* `isNeatAt_of_eventually`: a neat disc for sides which agree near the point.
* `eq_of_apply_eq`: the points of the half space which go to a part where a fan is a chart.
-/

open Set Filter Kuperberg Manifold3.KKT
open IsPresentedFraming (IsNeatAt)
open scoped ContDiff Topology Manifold

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]

/-- **A curve can be run through slowly**, so that it stays in a neighbourhood of its start. -/
theorem exists_slowCurve {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {U : Set M}
    (hU : U ∈ 𝓝 (c 0)) : ∃ η : ℝ, 0 < η ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t => c (η * Real.sin t)) ∧ (∀ t, c (η * Real.sin t) ∈ U) ∧
      mfderiv 𝓘(ℝ, ℝ) I (fun t => c (η * Real.sin t)) 0 (1 : ℝ) =
        η • (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuous.continuousAt.preimage_mem_nhds hU)
  have hs : ContDiff ℝ ∞ fun t : ℝ => δ / 2 * Real.sin t := contDiff_const.mul Real.contDiff_sin
  refine ⟨δ / 2, half_pos hδ, hc.comp hs.contMDiff, fun t => hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, Real.norm_of_nonneg (half_pos hδ).le]
    have := Real.abs_sin_le_one t
    rw [Real.norm_eq_abs]
    nlinarith
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => δ / 2 * Real.sin t) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (δ / 2)) := by
      have := ((Real.hasDerivAt_sin 0).const_mul (δ / 2)).hasFDerivAt
      rw [Real.cos_zero, mul_one] at this
      exact this.hasMFDerivAt
    have h2 : ∀ y : ℝ, y = 0 → HasMFDerivAt 𝓘(ℝ, ℝ) I c y
        (mfderiv 𝓘(ℝ, ℝ) I c 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      rintro _ rfl
      exact (hc.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := ((h2 _ (by simp)).comp 0 h1).mfderiv
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h3).trans ?_
    have h4 : ∀ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
        L.comp (ContinuousLinearMap.toSpanSingleton ℝ (δ / 2)) 1 = (δ / 2) • L 1 := fun L => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        one_mul, ← L.map_smul, smul_eq_mul, mul_one]
    exact h4 _

/-- **A neat disc for other sides** which are the same near the point. -/
theorem isNeatAt_of_eventually {H S H' S' D : Set M} {p : M} (h : IsNeatAt I H S D p)
    (hH : ∀ᶠ q in 𝓝 p, (q ∈ H' ↔ q ∈ H) ∧ (q ∈ S' ↔ q ∈ S)) : IsNeatAt I H' S' D p := by
  obtain ⟨f, hf, hf', hD, hc⟩ := h
  refine ⟨f, hf, hf', by filter_upwards [hD, hH] with q h1 h2 h3 using h1 (h2.1.1 h3),
    fun hp => ?_⟩
  obtain ⟨c, hc1, hc2, rfl, hc4⟩ := hc (hH.self_of_nhds.2.1 hp)
  obtain ⟨η, hη, h1, h2, h3⟩ := exists_slowCurve hc1 hH
  refine ⟨_, h1, fun t => ⟨(h2 t).1.2 (hc2 _).1, (h2 t).2.2 (hc2 _).2⟩, by simp, ?_⟩
  have h4 : deriv (f ∘ fun t => c (η * Real.sin t)) 0 = η * deriv (f ∘ c) 0 := by
    have h5 : HasDerivAt (fun t => η * Real.sin t) η 0 := by
      simpa using (Real.hasDerivAt_sin 0).const_mul η
    have h6 : HasDerivAt (f ∘ c) (deriv (f ∘ c) 0) (η * Real.sin 0) := by
      simpa using (differentiableAt_of_deriv_ne_zero hc4).hasDerivAt
    exact ((h6.comp 0 h5).deriv).trans (mul_comm _ _)
  rw [h4]
  exact mul_ne_zero hη.ne' hc4

/-- **Where a fan is a chart.** If a map of the lower half space, injective inside, is the map `κ`
in a half ball around a point of the plane, then no other points go to this part. -/
theorem eq_of_apply_eq [T2Space M] {Θ κ : VecThree → M} (hc : ContinuousOn Θ {v | v 2 ≤ 0})
    (hinj : InjOn Θ {v | v 2 < 0}) {x : VecThree} {r : ℝ} (hr : 0 < r) (hx : x 2 = 0)
    (hΘ : ∀ w, ‖w‖ ≤ 1 → w 2 ≤ 0 → Θ (x + r • w) = κ w) {v w : VecThree}
    (hκ : ∀ O ∈ 𝓝 w, κ '' O ∈ 𝓝 (κ w)) (hneg : ∀ v w, v 2 < 0 → Θ v = κ w → w 2 < 0)
    (hv : v 2 ≤ 0) (hw : ‖w‖ < 1) (he : Θ v = κ w) : v = x + r • w := by
  by_contra hne
  obtain ⟨O₁, O₂, hO₁, hO₂, hv₁, hw₂, hdis⟩ := t2_separation hne
  have hA : Continuous fun w : VecThree => x + r • w := by fun_prop
  have h1 := hκ _ (inter_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))
    ((hO₂.preimage hA).mem_nhds hw₂))
  have h2 : ∃ᶠ v' : VecThree in 𝓝 v, v' 2 < 0 := by
    have h4 := neBot_nhdsWithin_half (ε := -1) (by norm_num) (x := v) (by linarith)
    have h5 : ∀ᶠ v' in 𝓝[{v : VecThree | 0 < -1 * v 2}] v, v' 2 < 0 := by
      filter_upwards [self_mem_nhdsWithin] with v' hv'
      linarith [show 0 < -1 * v' 2 from hv']
    exact h5.frequently.filter_mono nhdsWithin_le_nhds
  have h3 := (hc v hv).eventually (he ▸ h1)
  obtain ⟨v', hv', h4, h5⟩ := (h2.and_eventually ((eventually_nhdsWithin_iff.1 h3).and
    (hO₁.mem_nhds hv₁))).exists
  obtain ⟨w', ⟨hw'1, hw'2⟩, he'⟩ := h4 hv'.le
  have hw'0 := hneg v' w' hv' he'.symm
  have h6 : (x + r • w') 2 < 0 := by
    have : (x + r • w') 2 = r * w' 2 := by simp [hx]
    exact this.trans_lt (mul_neg_of_pos_of_neg hr hw'0)
  rw [← hΘ w' (mem_ball_zero_iff.1 hw'1).le hw'0.le] at he'
  exact disjoint_left.1 hdis h5 (hinj h6 hv' he' ▸ hw'2)

end FurtherProofs.KuperbergFramed
