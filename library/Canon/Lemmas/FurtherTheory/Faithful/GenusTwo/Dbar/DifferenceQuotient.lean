/-
Removable singularities in smooth families.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.SmoothWithin

/-!
# Removable singularities in families

The difference quotient `(f z - f q) / (z - q)` of a holomorphic function has a removable
singularity at `q`.  In a smooth family of holomorphic functions it is smooth in the parameter and
the point together.

## Main results

* `FurtherTheory.Faithful.IsSmoothWithin.dslope`
-/

open Complex Filter Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] {f : E → ℂ → V} {R : Set E} {x₀ : E} {q : ℂ}

/-- **The difference quotients** of a smooth family of holomorphic functions are smooth. -/
theorem IsSmoothWithin.dslope
    (hf : IsSmoothWithin (fun y : E × ℂ => f y.1 y.2) (R ×ˢ univ) (x₀, q))
    (hd : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, q), DifferentiableAt ℂ (f y.1) y.2) :
    IsSmoothWithin (fun y : E × ℂ => _root_.dslope (f y.1) q y.2) (R ×ˢ univ) (x₀, q) := by
  obtain ⟨F, hF, hfF⟩ := hf
  set g : (E × ℂ) × ℝ → V := fun y =>
    fderiv ℝ F (y.1.1, q + y.2 * (y.1.2 - q)) ((0, 1) : E × ℂ) with hg
  refine ⟨fun y => ∫ t in (0 : ℝ)..1, g (y, t), contDiffAt_integral fun t _ => ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fderiv ℝ F) (x₀, q + t * (q - q)) := by
      rw [sub_self, mul_zero, add_zero]
      exact hF.fderiv_right (by simp)
    have h2 : ContDiffAt ℝ ∞ (fun y : (E × ℂ) × ℝ => (y.1.1, q + y.2 * (y.1.2 - q)))
        ((x₀, q), t) := by
      have h3 : ContDiff ℝ ∞ fun y : (E × ℂ) × ℝ => (y.2 : ℂ) :=
        ofRealCLM.contDiff.comp contDiff_snd
      exact contDiffAt_fst.fst.prodMk
        (contDiffAt_const.add (h3.contDiffAt.mul (contDiffAt_fst.snd.sub contDiffAt_const)))
    exact (ContDiffAt.comp ((x₀, q), t) h1 h2).clm_apply contDiffAt_const
  · have h1 : ∀ᶠ y in 𝓝 (x₀, q), DifferentiableAt ℝ F y :=
      ((hF.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
        hy.differentiableAt (by simp)
    have h2 := (hfF.and hd).and (h1.filter_mono nhdsWithin_le_nhds)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h2 ⊢
    obtain ⟨p, hp, r, hr, hpr⟩ := Filter.eventually_prod_iff.1 h2
    obtain ⟨ε, hε, hr⟩ := Metric.eventually_nhds_iff_ball.1 hr
    filter_upwards [hp.prod_mk (Metric.ball_mem_nhds q hε)] with y hy
    obtain ⟨hx, hz⟩ := hy
    have hu : DifferentiableOn ℂ (f y.1) (Metric.ball q ε) := fun w hw =>
      (hpr hx (hr w hw)).1.2.differentiableWithinAt
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, q + t * (y.2 - q) ∈ Metric.ball q ε := fun t ht => by
      have h3 := (convex_ball q ε).add_smul_sub_mem (Metric.mem_ball_self hε) hz ht
      rwa [real_smul] at h3
    have h3 : ∀ w ∈ Metric.ball q ε, deriv (f y.1) w = fderiv ℝ F (y.1, w) (0, 1) := fun w hw => by
      have h4 := ((hpr hx (hr w hw)).1.2.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
      have h5 : f y.1 =ᶠ[𝓝 w] fun w => F (y.1, w) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv using (hpr hx (hr v hv)).1.1
      have h6 := HasFDerivAt.comp w (g := F) (f := fun w => (y.1, w))
        (hpr hx (hr w hw)).2.hasFDerivAt (hasFDerivAt_prodMk_right y.1 w)
      rw [h5.fderiv_eq, show fderiv ℝ (fun w => F (y.1, w)) w = _ from h6.fderiv] at h4
      simpa using (congrArg (fun L : ℂ →L[ℝ] V => L 1) h4).symm
    have h4 : ∀ t ∈ Icc (0 : ℝ) 1, g (y, t) = deriv (f y.1) (q + t * (y.2 - q)) := fun t ht =>
      (h3 _ (hb t ht)).symm
    have h5 : (∫ t in (0 : ℝ)..1, g (y, t)) =
        ∫ t in (0 : ℝ)..1, deriv (f y.1) (q + t * (y.2 - q)) :=
      intervalIntegral.integral_congr fun t ht => h4 t (by rwa [uIcc_of_le zero_le_one] at ht)
    rw [h5]
    rcases eq_or_ne y.2 q with hq | hq
    · simp [hq]
    have hc : Continuous fun t : ℝ => q + t * (y.2 - q) := by fun_prop
    have h6 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f y.1 (q + t * (y.2 - q)))
        ((y.2 - q) • deriv (f y.1) (q + t * (y.2 - q))) t := fun t ht => by
      have h7 : HasDerivAt (fun t : ℝ => q + t * (y.2 - q)) (y.2 - q) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (y.2 - q)).const_add q
      exact (hu.differentiableAt (Metric.isOpen_ball.mem_nhds (hb t ht))).hasDerivAt.scomp t h7
    have h8 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t ht => h6 t (by rwa [uIcc_of_le zero_le_one] at ht)) ?_
    · rw [intervalIntegral.integral_smul, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero,
        add_sub_cancel] at h8
      rw [dslope_of_ne _ hq, slope_def_module, ← h8, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.2 hq), one_smul]
    · exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_const.smul
        ((hu.deriv Metric.isOpen_ball).continuousOn.comp hc.continuousOn hb))

end FurtherTheory.Faithful

end
