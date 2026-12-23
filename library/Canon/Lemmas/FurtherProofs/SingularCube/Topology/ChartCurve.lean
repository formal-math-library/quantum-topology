/-
Curves of space read in a chart at a crossing.
-/
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Smoothing

/-!
# Curves read in a chart at a crossing

A link that is the turned picture of a crossing in a chart runs there along the arcs of the
picture.  If the picture is turned to one of the two smoothings, then the first coordinate of the
chart is monotone along the link, and outside the unit ball the link runs along the rays.

## Main definitions and results

* `FurtherProofs.SingularCube.chartCurve`: a curve read in a chart.
* `FurtherProofs.SingularCube.IsChartSystem.deriv_chartCurve_zero_ne_zero`: the first coordinate
  is monotone along a smoothing.
* `FurtherProofs.SingularCube.IsChartSystem.deriv_chartCurve_of_one_lt_norm`: outside the ball
  the link runs along the rays.
-/

open Set Filter Topology Diagram
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- The curve `γ` read in the chart `φ`. -/
def chartCurve (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Function.invFun φ (γ u)

variable {n m : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}

namespace IsCrossingChart

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- In the range of the chart the chart carries the curve read in it to the curve. -/
theorem apply_chartCurve (h : γ s ∈ range φ) : φ (chartCurve φ γ s) = γ s := Function.invFun_eq h

variable (hφ : IsCrossingChart K φ)
include hφ

/-- A curve stays in the range of the chart for a while. -/
theorem eventually_mem_range (hγ : ContDiff ℝ ∞ γ) (h : γ s ∈ range φ) :
    ∀ᶠ u in 𝓝 s, γ u ∈ range φ :=
  hγ.continuous.continuousAt.eventually (hφ.isOpenMap.isOpen_range.mem_nhds h)

/-- In the range of the chart a smooth curve read in it is smooth. -/
theorem contDiffAt_chartCurve (hγ : ContDiff ℝ ∞ γ) (h : γ s ∈ range φ) :
    ContDiffAt ℝ ∞ (chartCurve φ γ) s :=
  (contMDiffAt_iff_contDiffAt.1 (Manifold.contMDiffAt_invFun_of_isLocalDiffeomorph
    (Skein.isLocalDiffeomorph_of_preserves hφ.isOrientedBall.1 hφ.isOrientedBall.2.1) hφ.injective
      h)).comp s hγ.contDiffAt

/-- The differential of the chart carries the velocity of the curve read in it to the velocity of
the curve. -/
theorem fderiv_deriv_chartCurve (hγ : ContDiff ℝ ∞ γ) (h : γ s ∈ range φ) :
    fderiv ℝ φ (chartCurve φ γ s) (deriv (chartCurve φ γ) s) = deriv γ s := by
  have h1 := ((contMDiff_iff_contDiff.1 hφ.isOrientedBall.1).differentiable (by simp)
    (chartCurve φ γ s)).hasFDerivAt.comp_hasDerivAt s
      ((hφ.contDiffAt_chartCurve hγ h).differentiableAt (by simp)).hasDerivAt
  refine h1.unique ((hγ.differentiable (by simp) s).hasDerivAt.congr_of_eventuallyEq ?_)
  filter_upwards [hφ.eventually_mem_range hγ h] with u hu using apply_chartCurve hu

end IsCrossingChart

/-- A curve in the picture of a crossing runs along one of its two arcs. -/
theorem exists_eq_smul_deriv_pictureArc {p : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hp : HasDerivAt p w s) (h : ∀ᶠ u in 𝓝 s, p u ∈ longArcs) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ w = w 2 • deriv (pictureArc e) (p s 2) := by
  obtain ⟨e, he, hpe⟩ := exists_eq_pictureArc h.self_of_nhds
  refine ⟨e, he, ?_⟩
  have h0 : 0 < e * p s 0 := by
    rw [hpe]
    exact (pictureArc_mem he _).2
  have hc : ∀ k, HasDerivAt (fun u => p u k) (w k) s := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s hp
  have h1 : ∀ᶠ u in 𝓝 s, 0 < e * p u 0 :=
    ((hc 0).continuousAt.const_mul e).eventually_const_lt h0
  refine hp.unique ((((contDiff_pictureArc e).differentiable (by simp) _).hasDerivAt.scomp s
    (hc 2)).congr_of_eventuallyEq ?_)
  filter_upwards [h, h1] with u hu hu' using eq_pictureArc hu he hu'

/-- The velocity of an arc of the picture. -/
theorem deriv_pictureArc (e u : ℝ) :
    deriv (pictureArc e) u 1 = e ∧ deriv (pictureArc e) u 2 = 1 := by
  have h : ∀ k, HasDerivAt (fun u => pictureArc e u k) (deriv (pictureArc e) u k) u := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt u
      ((contDiff_pictureArc e).differentiable (by simp) u).hasDerivAt
  exact ⟨(h 1).unique (((hasDerivAt_id u).const_mul e).congr_deriv (mul_one e)),
    (h 2).unique (hasDerivAt_id u)⟩

/-- A curve on the rays runs along them. -/
theorem exists_eq_smul_of_isRayPoint {p : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hp : HasDerivAt p w s) (h : ∀ᶠ u in 𝓝 s, IsRayPoint (p u))
    (h0 : p s ≠ 0) : p s 0 ≠ 0 ∧ w = (w 0 / p s 0) • p s := by
  have hr := h.self_of_nhds
  have hp0 : p s 0 ≠ 0 := fun hz => h0 <| by
    have h1 := hr.1
    have h2 := hr.2.1
    rw [hz, zero_pow two_ne_zero, sq_eq_zero_iff] at h1 h2
    ext k
    fin_cases k
    · exact hz
    · exact h1
    · exact h2
  have hc : ∀ k, HasDerivAt (fun u => p u k) (w k) s := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s hp
  have hk : ∀ k, (∀ᶠ u in 𝓝 s, p u k ^ 2 = p u 0 ^ 2) → w k = w 0 / p s 0 * p s k := by
    intro k hk
    have h1 := ((hc k).fun_pow 2).unique (((hc 0).fun_pow 2).congr_of_eventuallyEq hk)
    have h2 := hk.self_of_nhds
    have hpk : p s k ≠ 0 := fun hz => by
      rw [hz, zero_pow two_ne_zero] at h2
      exact hp0 (sq_eq_zero_iff.1 h2.symm)
    push_cast at h1
    field_simp
    refine mul_left_cancel₀ hpk ?_
    linear_combination p s 0 * h1 / 2 - w 0 * h2
  refine ⟨hp0, ?_⟩
  ext k
  fin_cases k
  · exact (div_mul_cancel₀ _ hp0).symm
  · exact hk 1 (h.mono fun u hu => hu.1)
  · exact hk 2 (h.mono fun u hu => hu.2.1)

/-- A smoothed crossing is in one of two states. -/
theorem eq_zero_or_eq_one {j : ZMod 3} (hj : j ≠ 2) : j = 0 ∨ j = 1 := by
  revert j
  decide

namespace IsChartSystem

variable {ι : Type*} {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hφ : IsChartSystem K φ) {v : ι → ZMod 3}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  (hL : L.carrier = smoothing K φ v) {i : ι} {k : Fin m} (h : L k s ∈ range (φ i))
include hφ hL h

/-- In the chart the smoothing runs in the turned picture. -/
theorem eventually_mem_longArcs :
    ∀ᶠ u in 𝓝 s, (Knot.saddleTurn (v i)).symm (chartCurve (φ i) (L k) u) ∈ longArcs := by
  filter_upwards [(hφ.isCrossingChart i).eventually_mem_range (L.contDiff k) h] with u hu
  rw [← hφ.mem_smoothing_iff, IsCrossingChart.apply_chartCurve hu, ← hL]
  exact mem_iUnion.2 ⟨k, mem_range_self u⟩

/-- The velocity of a smoothing in the turned picture. -/
theorem exists_deriv_chartCurve_eq : ∃ w : EuclideanSpace ℝ (Fin 3), w 1 ≠ 0 ∧ w 2 ≠ 0 ∧
    deriv (chartCurve (φ i) (L k)) s = Knot.saddleTurn (v i) w := by
  have hi := hφ.isCrossingChart i
  have hβ := ((hi.contDiffAt_chartCurve (L.contDiff k) h).differentiableAt (by simp)).hasDerivAt
  set β := chartCurve (φ i) (L k)
  set R := Knot.saddleTurn (v i)
  have h1 : HasDerivAt (fun u => R.symm (β u)) (R.symm (deriv β s)) s :=
    R.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s hβ
  obtain ⟨e, he, hw⟩ := exists_eq_smul_deriv_pictureArc h1 (hφ.eventually_mem_longArcs hL h)
  set w := R.symm (deriv β s) with hwdef
  obtain ⟨hd1, hd2⟩ := deriv_pictureArc e (R.symm (β s) 2)
  have hw2 : w 2 ≠ 0 := by
    intro h2
    rw [h2, zero_smul, hwdef, map_eq_zero_iff _ R.symm.injective] at hw
    have h3 := hi.fderiv_deriv_chartCurve (L.contDiff k) h
    rw [show deriv (chartCurve (φ i) (L k)) s = 0 from hw, map_zero] at h3
    exact L.deriv_ne_zero k s h3.symm
  have hw1 : w 1 = w 2 * e := by
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hw
    simpa only [PiLp.smul_apply, smul_eq_mul, hd1] using h2
  refine ⟨w, ?_, hw2, (R.apply_symm_apply _).symm⟩
  rw [hw1]
  exact mul_ne_zero hw2 fun h3 => by rw [h3] at he; norm_num at he

/-- **Along a smoothing the first coordinate is monotone.** -/
theorem deriv_chartCurve_zero_ne_zero (hv : v i ≠ 2) :
    deriv (chartCurve (φ i) (L k)) s 0 ≠ 0 := by
  obtain ⟨w, hw1, hw2, hw⟩ := hφ.exists_deriv_chartCurve_eq hL h
  rw [hw]
  rcases eq_zero_or_eq_one hv with h0 | h0 <;> rw [h0]
  exacts [hw2, hw1]

/-- **Outside the ball the link runs along the rays.** -/
theorem deriv_chartCurve_of_one_lt_norm (h1 : 1 < ‖chartCurve (φ i) (L k) s‖) :
    IsRayPoint (chartCurve (φ i) (L k) s) ∧ chartCurve (φ i) (L k) s 0 ≠ 0 ∧
      deriv (chartCurve (φ i) (L k)) s =
        (deriv (chartCurve (φ i) (L k)) s 0 / chartCurve (φ i) (L k) s 0) •
          chartCurve (φ i) (L k) s := by
  have hβ := (hφ.isCrossingChart i).contDiffAt_chartCurve (L.contDiff k) h
  have h2 : ∀ᶠ u in 𝓝 s, IsRayPoint (chartCurve (φ i) (L k) u) := by
    filter_upwards [hφ.eventually_mem_longArcs hL h,
      hβ.continuousAt.norm.eventually_const_lt h1] with u hu hu1
    exact (ballEquation_eq_zero_iff_ray (by nlinarith)).1
      ((saddleTurn_symm_mem_longArcs _ hu1.le).1 hu)
  refine ⟨h2.self_of_nhds, exists_eq_smul_of_isRayPoint
    (hβ.differentiableAt (by simp)).hasDerivAt h2 fun h0 => ?_⟩
  rw [h0, norm_zero] at h1
  linarith

end IsChartSystem

end FurtherProofs.SingularCube
