/-
Smaller discs at the ends of a tube.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Tubed

/-!
# Smaller discs at the ends of a tube

The discs at the ends of a tube may be replaced by smaller ones about the same points.

## Main results

* `FurtherNotions.KnotFloer.IsTube.scale`.
-/

open Set Metric Function
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

/-- Smaller discs do as well. -/
theorem IsTube.scale {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
    [ChartedSpace ℂ S'] {f : OpenPartialHomeomorph S S'} {b : Bool → ℂ → S} {ν : ℝ × Circle → S'}
    (h : IsTube f b ν) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsTube f (fun c v => b c (r * v)) fun p => ν (r * p.1, p.2) := by
  have hr0 : 0 < r := hr.1
  have hball : ∀ {v : ℂ}, v ∈ ball (0 : ℂ) 1 → (r : ℂ) * v ∈ ball (0 : ℂ) 1 := fun {v} hv => by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_mul, Complex.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg v, hr.2]
  have hA : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun v : ℂ => (r : ℂ) * v :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hAi : Injective fun v : ℂ => (r : ℂ) * v :=
    mul_right_injective₀ (Complex.ofReal_ne_zero.2 hr0.ne')
  have hD : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      fun p : ℝ × Circle => (r * p.1, p.2) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hDi : Injective fun p : ℝ × Circle => (r * p.1, p.2) := fun p q h =>
    Prod.ext (mul_left_cancel₀ hr0.ne' (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hDm : MapsTo (fun p : ℝ × Circle => (r * p.1, p.2)) (Ioo (-1) 1 ×ˢ univ)
      (Ioo (-1) 1 ×ˢ univ) := fun p hp =>
    ⟨⟨by change -1 < r * p.1; nlinarith [hp.1.1, hr.2],
      by change r * p.1 < 1; nlinarith [hp.1.2, hr.2]⟩, mem_univ _⟩
  have himg (c : Bool) : (fun v => b c (r * v)) '' ball 0 1 ⊆ b c '' ball 0 1 :=
    image_subset_iff.2 fun _ hv => mem_image_of_mem (b c) (hball hv)
  refine
    { source_eq := by simpa using h.source_eq
      target_eq := by simpa using h.target_eq
      contMDiffOn := h.contMDiffOn
      contMDiffOn_symm := h.contMDiffOn_symm
      isOrientationPreservingOn := h.isOrientationPreservingOn
      contMDiffOn_disc := fun c => (h.contMDiffOn_disc c).comp hA.contMDiffOn fun _ => hball
      bijective_mfderiv_disc := fun c v hv => ?_
      injOn_disc := fun c => (h.injOn_disc c).comp hAi.injOn fun _ => hball
      disjoint_disc := h.disjoint_disc.mono (himg true) (himg false)
      contMDiffOn_tube := h.contMDiffOn_tube.comp hD.contMDiffOn hDm
      injOn_tube := h.injOn_tube.comp hDi.injOn hDm
      apply_disc := fun t ht u => ?_ }
  · have hc := mfderiv_comp v (((h.contMDiffOn_disc c).contMDiffAt
      (isOpen_ball.mem_nhds (hball hv))).mdifferentiableAt (by simp))
        (hA.mdifferentiableAt (by simp))
    have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun v : ℂ => (r : ℂ) * v) v =
        r • ContinuousLinearMap.id ℝ ℂ := by
      rw [mfderiv_eq_fderiv]
      refine (((hasFDerivAt_id v).const_smul r).congr_of_eventuallyEq ?_).fderiv
      exact Filter.Eventually.of_forall fun v => (Complex.real_smul).symm
    change Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (b c ∘ fun v : ℂ => (r : ℂ) * v) v)
    rw [hc]
    refine (h.bijective_mfderiv_disc c _ (hball hv)).comp ?_
    rw [hd]
    exact MulAction.bijective₀ hr0.ne'
  · have := h.apply_disc (r * t) ⟨mul_pos hr0 ht.1, by nlinarith [ht.1, ht.2, hr.2]⟩ u
    simpa only [Complex.ofReal_mul, mul_assoc, mul_neg] using this

end FurtherNotions.KnotFloer
