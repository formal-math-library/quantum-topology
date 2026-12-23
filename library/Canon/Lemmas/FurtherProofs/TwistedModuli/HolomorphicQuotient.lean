/-
A continuous quotient of holomorphic functions is holomorphic.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Canon.Lemmas.FurtherProofs.TwistedModuli.HolomorphicZeros
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Continuous quotients of holomorphic functions

A continuous function `φ` of several complex variables with `u φ = w` for holomorphic functions `u`
and `w`, where `u` is not zero on an open set, is holomorphic: on complex lines its singularities
are removable, so it is the average of its values over small circles on which `u` has no zeros.

## Main results

* `TwistedModuli.contDiffAt_of_mul_eq`
-/

open Set Filter Metric Complex FurtherTheory.Faithful
open scoped Topology ContDiff Real

namespace TwistedModuli

/-- On a line a continuous quotient of holomorphic functions is holomorphic. -/
theorem diffContOnCl_of_mul_eq {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {g u w : ℂ → ℂ}
    (hg : ContinuousOn g O) (hu : DifferentiableOn ℂ u O) (hw : DifferentiableOn ℂ w O)
    (h : ∀ t ∈ O, u t * g t = w t) {s : ℂ} (hs : s ∈ O) (hs0 : u s ≠ 0) {r : ℝ}
    (hr : closedBall 0 r ⊆ O) : DiffContOnCl ℂ g (ball 0 r) := by
  have ha : AnalyticOnNhd ℂ u O := hu.analyticOnNhd hO
  refine DifferentiableOn.diffContOnCl fun t ht => ?_
  replace ht : t ∈ O := hr (closure_ball_subset_closedBall ht)
  have h1 : ∀ᶠ z in 𝓝[≠] t, u z ≠ 0 :=
    (ha t ht).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 =>
      hs0 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ht h0 hs)
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (hg.continuousAt (hO.mem_nhds ht))).differentiableAt.differentiableWithinAt
  filter_upwards [h1, eventually_nhdsWithin_of_eventually_nhds (hO.eventually_mem ht)] with z hz hzO
  refine (((hw.differentiableAt (hO.mem_nhds hzO)).div (hu.differentiableAt (hO.mem_nhds hzO))
    hz)).congr_of_eventuallyEq ?_
  have h2 := (hu.differentiableAt (hO.mem_nhds hzO)).continuousAt.eventually_ne hz
  filter_upwards [h2, hO.eventually_mem hzO] with y hy hyO
  exact (eq_div_iff hy).2 ((mul_comm _ _).trans (h y hyO))

/-- **A continuous quotient of holomorphic functions is holomorphic.** -/
theorem contDiffAt_of_mul_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ u w : V → ℂ}
    {z₀ : V} (hφ : ∀ᶠ z in 𝓝 z₀, ContinuousAt φ z)
    (hu : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ u z ∧ DifferentiableAt ℂ u z)
    (hw : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ w z ∧ DifferentiableAt ℂ w z)
    (h : ∀ᶠ z in 𝓝 z₀, u z * φ z = w z) (h0 : ∃ᶠ z in 𝓝 z₀, u z ≠ 0) :
    ContDiffAt ℝ ∞ φ z₀ ∧ ∀ v, fderiv ℝ φ z₀ (I • v) = I * fderiv ℝ φ z₀ v := by
  obtain ⟨R, hR, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.and (hu.and (hw.and h)))
  obtain ⟨z₁, hz₁, hz₁B⟩ := (h0.and_eventually (ball_mem_nhds z₀ hR)).exists
  let e := z₁ - z₀
  let l (z : V) (t : ℂ) : V := z + t • e
  have hl (z : V) : Differentiable ℂ (l z) := by fun_prop
  have hlc : Continuous fun p : V × ℂ => l p.1 p.2 := by fun_prop
  have hO (z : V) : IsOpen (l z ⁻¹' ball z₀ R) := isOpen_ball.preimage (hl z).continuous
  have hOc (z : V) : IsPreconnected (l z ⁻¹' ball z₀ R) :=
    (convex_line (convex_ball z₀ R) z e).isPreconnected
  have hu' (z : V) : DifferentiableOn ℂ (fun t => u (l z t)) (l z ⁻¹' ball z₀ R) := fun t ht =>
    ((hB _ ht).2.1.2.comp t (hl z t)).differentiableWithinAt
  have hw' (z : V) : DifferentiableOn ℂ (fun t => w (l z t)) (l z ⁻¹' ball z₀ R) := fun t ht =>
    ((hB _ ht).2.2.1.2.comp t (hl z t)).differentiableWithinAt
  -- a circle without zeros
  have hz₀ : l z₀ 0 = z₀ := by simp [l]
  have h1 : l z₀ 1 = z₁ := by simp [l, e]
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), u (l z₀ t) ≠ 0 := by
    have ha := (hu' z₀).analyticOnNhd (hO z₀)
    have h0O : (0 : ℂ) ∈ l z₀ ⁻¹' ball z₀ R := by
      rw [mem_preimage, hz₀]
      exact mem_ball_self hR
    refine (ha 0 h0O).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h3 => hz₁ ?_
    rw [← h1]
    refine ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hOc z₀) h0O h3 ?_
    rw [mem_preimage, h1]
    exact hz₁B
  obtain ⟨r, hr, hru⟩ : ∃ r > 0, ∀ t ∈ closedBall (0 : ℂ) r,
      l z₀ t ∈ ball z₀ R ∧ (t ≠ 0 → u (l z₀ t) ≠ 0) := by
    have h3 : ∀ᶠ t in 𝓝 (0 : ℂ), l z₀ t ∈ ball z₀ R ∧ (t ≠ 0 → u (l z₀ t) ≠ 0) :=
      ((hO z₀).eventually_mem (by
        rw [mem_preimage, hz₀]
        exact mem_ball_self hR)).and (eventually_nhdsWithin_iff.1 h2)
    exact Metric.nhds_basis_closedBall.eventually_iff.1 h3
  have hrs (t : ℂ) (ht : t ∈ sphere (0 : ℂ) r) : u (l z₀ t) ≠ 0 :=
    (hru t (sphere_subset_closedBall ht)).2 (ne_of_mem_sphere ht hr.ne')
  have h3 : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ closedBall (0 : ℂ) r, l z t ∈ ball z₀ R :=
    (isCompact_closedBall 0 r).eventually_forall_of_forall_eventually fun t ht =>
      hlc.continuousAt.eventually_mem (isOpen_ball.mem_nhds (hru t ht).1)
  have h4 : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ sphere (0 : ℂ) r, u (l z t) ≠ 0 :=
    (isCompact_sphere 0 r).eventually_forall_of_forall_eventually fun t ht =>
      (ContinuousAt.comp (g := u) (f := fun p : V × ℂ => l p.1 p.2) (x := (z₀, t))
        (hB _ (hru t (sphere_subset_closedBall ht)).1).2.1.2.continuousAt
          hlc.continuousAt).eventually_ne (hrs t ht)
  -- the mean over the circle
  let c (t : ℝ) : ℂ := circleMap 0 r (2 * π * t)
  have hc : ContDiff ℝ ∞ c := (contDiff_circleMap 0 r).comp (by fun_prop)
  have hcs (t : ℝ) : c t ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr.le _
  let q (p : V × ℝ) : ℂ := w (l p.1 (c p.2)) * (u (l p.1 (c p.2)))⁻¹
  have hq (t : ℝ) : ContDiffAt ℝ ∞ q (z₀, t) := by
    have h5 : ContDiff ℝ ∞ fun p : V × ℝ => l p.1 (c p.2) :=
      contDiff_fst.add ((hc.comp contDiff_snd).smul contDiff_const)
    have h6 := hB _ (hru _ (sphere_subset_closedBall (hcs t))).1
    exact (ContDiffAt.comp (z₀, t) (g := w) h6.2.2.1.1 h5.contDiffAt).mul
      ((ContDiffAt.comp (z₀, t) (g := u) h6.2.1.1 h5.contDiffAt).inv (hrs _ (hcs t)))
  have hφq : φ =ᶠ[𝓝 z₀] fun z => ∫ t in (0 : ℝ)..1, q (z, t) := by
    filter_upwards [h3, h4] with z hz hz'
    have hrr : ((r : ℝ) : ℂ) ∈ sphere (0 : ℂ) r := by simp [abs_of_pos hr]
    have h5 := diffContOnCl_of_mul_eq (hO z) (hOc z) (g := fun t => φ (l z t))
      (fun t ht => ((hB _ ht).1.comp (hl z).continuous.continuousAt).continuousWithinAt) (hu' z)
      (hw' z) (fun t ht => (hB _ ht).2.2.2) (hz _ (sphere_subset_closedBall hrr)) (hz' _ hrr) hz
    rw [← abs_of_pos hr] at h5
    have h6 := h5.circleAverage
    rw [show l z 0 = z by simp [l]] at h6
    rw [← h6, Real.circleAverage_def]
    have h7 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun θ => φ (l z (circleMap 0 r θ))) Real.two_pi_pos.ne'
    rw [mul_zero, mul_one] at h7
    rw [← h7]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact (eq_mul_inv_iff_mul_eq₀ (hz' _ (hcs t))).2
      ((mul_comm _ _).trans (hB _ (hz _ (sphere_subset_closedBall (hcs t)))).2.2.2)
  refine ⟨(contDiffAt_integral fun t _ => hq t).congr_of_eventuallyEq hφq, fun v => ?_⟩
  rw [hφq.fderiv_eq, fderiv_integral fun t _ => (hq t).of_le (by simp),
    fderiv_integral fun t _ => (hq t).of_le (by simp), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h5 := hB _ (hru _ (sphere_subset_closedBall (hcs t))).1
  have h5' : DifferentiableAt ℂ (fun z => l z (c t)) z₀ := by fun_prop
  have h6 : DifferentiableAt ℂ (fun z => q (z, t)) z₀ :=
    (DifferentiableAt.comp z₀ (g := w) h5.2.2.1.2 h5').mul
      ((DifferentiableAt.comp z₀ (g := u) h5.2.1.2 h5').inv (hrs _ (hcs t)))
  have h7 := fderiv_left ((hq t).differentiableAt (by simp))
  rw [h7, h7, h6.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ (fun z => q (z, t)) z₀).map_smul I v

end TwistedModuli
