/-
The obstruction to solving the equation linearised at a constant disk on one curve.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.StandardPath
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# A linearised equation that is not onto

In the plane, with the real axis as both curves, the equation linearised at a constant disk is,
in any frame, `∂η/∂s + i ∂η/∂t = g` for sections `η` real on both edges and vanishing at both
ends.  The integral of the imaginary part of the left hand side over the strip is zero, so the
equation has no solution when `Im g` is non-negative and not zero.

## Main results

* `HeegaardFloer.StripObstruction.not_surjOn_operator`: the operator is not onto.
* `HeegaardFloer.StripObstruction.exists_isLinearization`: at every disk of the class of the
  constant one there is such an operator: every such disk is constant, by the maximum principle.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory Filter

noncomputable section

namespace HeegaardFloer
namespace StripObstruction

open PlaneModel

/-- The velocities of the curves in the real axis of the plane are real. -/
theorem tangentVectors_subset (x : Fin 1 → ℂ) :
    tangentVectors (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | w.im = 0}) x ⊆
      realVectors 1 := by
  rintro v ⟨c, hc, hsub, -, rfl⟩ k
  have him : ∀ τ, (c τ k).im = 0 := fun τ => by
    obtain ⟨p, hp, he⟩ := hsub (mem_range_self τ)
    rw [← he]
    exact hp k
  have hd : DifferentiableAt ℝ c 0 :=
    ((contMDiff_iff_contDiff.1 hc).differentiable (by simp)).differentiableAt
  show ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) c 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) k).im = 0
  rw [mfderiv_eq_fderiv]
  have h := (Complex.imCLM.comp (ContinuousLinearMap.proj k : (Fin 1 → ℂ) →L[ℝ] ℂ)).hasFDerivAt.comp
    (0 : ℝ) hd.hasFDerivAt
  rw [show (⇑(Complex.imCLM.comp (ContinuousLinearMap.proj k : (Fin 1 → ℂ) →L[ℝ] ℂ)) ∘ c) =
    fun _ => (0 : ℝ) from funext him] at h
  exact (DFunLike.congr_fun (h.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ))) (1 : ℝ) :)

theorem uniqueDiffOn_strip : UniqueDiffOn ℝ strip :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

theorem strip_mem_nhds {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : strip ∈ 𝓝 p :=
  mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)

theorem closure_interior_strip : strip ⊆ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  rfl

variable {x y : Fin 1 → ℂ}
  {φ : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | w.im = 0})
    (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | w.im = 0}) x y}

/-- Along a constant disk of the plane with the real axis as both curves, the linearised operator
is not onto the sections that decay. -/
theorem not_surjOn_operator (r : StripRep 1 (Fin 1 → ℂ)) (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = 0)
    (hlin : r.IsLinearization fun _ _ =>
      (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ) :
    ¬ SurjOn
      (r.operator fun _ _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ)
      (stripSections 1) (stripTargets 1) := by
  obtain ⟨-, hinv, hsm, -, hedge, hend₀, hend₁⟩ := hr
  have hFv : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => r.frame a.1 a.2) (strip ×ˢ univ) :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiff_snd_tangentBundle_modelSpace (Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)).comp_contMDiffOn hsm)
  have hFc : ContinuousOn r.frame strip := continuousOn_clm_apply.2 fun v =>
    hFv.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun p hp => ⟨hp, trivial⟩
  have hchart : ∀ z p, r.frameInChart z p = r.frame p := fun z p => by
    simp [StripRep.frameInChart, chartAt_self_eq]
    exact ContinuousLinearMap.id_comp _
  set p₀ : ℝ × ℝ := (1 / 2, 0) with hp₀
  have hp₀i : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨by norm_num [hp₀], trivial⟩
  have hp₀s : p₀ ∈ strip := mem_of_mem_nhds (strip_mem_nhds hp₀i)
  set w : Fin 1 → ℂ := r.coframe p₀ fun _ => Complex.I with hw
  have hone : (r.frame p₀ w 0).im = 1 := by
    have := DFunLike.congr_fun (hinv p₀ hp₀s).1 fun _ => Complex.I
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [hw, this, Complex.I_im]
  set h : ℝ × ℝ → ℝ := fun p => (r.frame p w 0).im with hh
  have hhc : ContinuousOn h strip := by
    exact Complex.continuous_im.comp_continuousOn ((continuous_apply 0).comp_continuousOn
      ((continuousOn_clm_apply.1 hFc) w))
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε,
      p ∈ strip ∧ 0 < h p ∧ |p.2| < 1 := by
    refine Metric.eventually_nhds_iff_ball.1 ?_
    have hat : ContinuousAt h p₀ := hhc.continuousAt (strip_mem_nhds hp₀i)
    filter_upwards [strip_mem_nhds hp₀i, hat.eventually (lt_mem_nhds (show (0 : ℝ) < h p₀ by
      rw [hh]; show (0 : ℝ) < (r.frame p₀ w 0).im; rw [hone]; exact one_pos)),
      (continuous_snd.abs.continuousAt (x := p₀)).eventually (gt_mem_nhds (show |p₀.2| < 1 by
        simp [hp₀]))] with p h1 h2 h3 using ⟨h1, h2, h3⟩
  let ρ : ContDiffBump p₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set f : ℝ × ℝ → Fin 1 → ℂ := fun p => ρ p • w with hf
  have hρ0 : ∀ p, p ∉ Metric.ball p₀ ε → ρ p = 0 := fun p hp => ρ.zero_of_le_dist (by
    simp only [Metric.mem_ball, not_lt] at hp
    show ε / 2 ≤ dist p p₀
    linarith)
  have hfd : ContDiff ℝ ∞ f := ρ.contDiff.smul contDiff_const
  have hfmem : f ∈ stripTargets 1 := by
    refine ⟨fun p hp => ?_, hfd.contDiffOn, fun n => ?_⟩
    · simp [hf, hρ0 p fun hb => hp (hball p hb).1]
    · have hcs : HasCompactSupport f := ρ.hasCompactSupport.smul_right
      obtain ⟨C, hC⟩ := (hfd.continuous_iteratedFDeriv (m := n)
        (by exact_mod_cast le_top)).bounded_above_of_compact_support
        (hcs.iteratedFDeriv n)
      refine ⟨1, one_pos, C * Real.exp 1, fun p hp => ?_⟩
      rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_strip
        (hfd.of_le (by exact_mod_cast le_top)).contDiffAt hp]
      by_cases ht : p ∈ tsupport (iteratedFDeriv ℝ n f)
      · have h2 : |p.2| ≤ 1 := by
          have : p ∈ Metric.closedBall p₀ (ε / 2) := by
            have := tsupport_iteratedFDeriv_subset n ht
            have h3 : tsupport f ⊆ tsupport ρ := tsupport_smul_subset_left _ _
            exact ρ.tsupport_eq ▸ h3 this
          exact (hball p (Metric.closedBall_subset_ball (by linarith) this)).2.2.le
        calc ‖iteratedFDeriv ℝ n f p‖ ≤ C := hC p
          _ = C * Real.exp 1 * Real.exp (-1) := by rw [mul_assoc, ← Real.exp_add]; simp
          _ ≤ C * Real.exp 1 * Real.exp (-1 * |p.2|) := by
            have : 0 ≤ C := le_trans (norm_nonneg _) (hC p)
            gcongr
            linarith
      · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
        have : 0 ≤ C := le_trans (norm_nonneg _) (hC p)
        positivity
  intro hsurj
  obtain ⟨ξ, hξ, hDξ⟩ := hsurj hfmem
  obtain ⟨⟨-, hξd, hξb⟩, hξe⟩ := id hξ
  set η : ℝ × ℝ → Fin 1 → ℂ := fun p => r.frame p (ξ p) with hη
  have hηd : ContDiffOn ℝ ∞ η strip :=
    hFv.comp (contDiffOn_id.prodMk hξd) fun p hp => ⟨hp, trivial⟩
  let P : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj 0
  set u : ℝ × ℝ → ℝ := fun p => (η p 0).im with hu
  set v : ℝ × ℝ → ℝ := fun p => (η p 0).re with hv
  set u' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p => (Complex.imCLM.comp P).comp (fderivWithin ℝ η strip p)
    with hu'
  set v' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p => (Complex.reCLM.comp P).comp (fderivWithin ℝ η strip p)
    with hv'
  have hDc := hηd.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)
  have hdiv : EqOn (fun p => u' p (1, 0) + v' p (0, 1)) (fun p => ρ p * h p) strip := by
    refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun p hp => ?_) ?_ ?_
      (prod_mono Ioo_subset_Icc_self Subset.rfl) closure_interior_strip
    · have hnh := strip_mem_nhds hp
      have hz : (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (r.map p) (r.map p')) =ᶠ[𝓝 p] fun _ => 0 :=
        eventually_of_mem hnh fun q hq => by simp [hmap q hq, chartAt_self_eq]
      have hl := hlin ξ hξ p hp
      simp only [hchart, hz.fderiv_eq, fderiv_const_apply, zero_apply,
        map_zero, add_zero, hDξ] at hl
      have hW : fderivWithin ℝ η strip p = fderiv ℝ η p := fderivWithin_of_mem_nhds hnh
      have := congrArg (fun z : Fin 1 → ℂ => (z 0).im) hl
      simp [hf] at this
      simp [hu', hv', hW, hh, P]
      rw [this]
      change _ = ((fderiv ℝ η p) (1, 0) 0 + Complex.I * (fderiv ℝ η p) (0, 1) 0).im
      simp
    · exact ((((continuous_const (y := Complex.imCLM.comp P)).continuousOn.clm_comp hDc).clm_apply
        continuousOn_const).add
          (((continuous_const (y := Complex.reCLM.comp P)).continuousOn.clm_comp hDc).clm_apply
            continuousOn_const))
    · exact ρ.continuous.continuousOn.mul hhc
  have hbd : ∀ σ : ℤˣ, ∀ z : Fin 1 → ℂ, r.HasEnd z σ → ∃ K R : ℝ, ∀ p ∈ strip,
      R ≤ ((σ : ℤ) : ℝ) * p.2 → ‖r.frame p‖ ≤ K := by
    rintro σ z ⟨l, -, -, -, -, -, hconv, -⟩
    obtain ⟨δ, hδ, C, R, hR⟩ := hconv 0
    have hC : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ‖r.frame p - l p.1‖ ≤ |C| := by
      intro p hp hpR
      have := hR p hp hpR
      rw [norm_iteratedFDerivWithin_zero, hchart] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans ?_)
      exact mul_le_of_le_one_right (abs_nonneg C)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg p.2]))
    obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn
      ((hFc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, trivial⟩ :
        ContinuousOn (fun s : ℝ => r.frame (s, ((σ : ℤ) : ℝ) * R))
          (Icc 0 1)))).isBounded.exists_norm_le
    refine ⟨|C| + (|C| + K), R, fun p hp hpR => ?_⟩
    have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have h1 : ‖r.frame (p.1, ((σ : ℤ) : ℝ) * R) - l p.1‖ ≤ |C| :=
      hC (p.1, ((σ : ℤ) : ℝ) * R) ⟨hp.1, trivial⟩ (by
      show R ≤ ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * R)
      rw [← mul_assoc, hσ, one_mul])
    have h2 := hC p hp hpR
    have h3 : ‖r.frame (p.1, ((σ : ℤ) : ℝ) * R)‖ ≤ K := hK _ ⟨p.1, hp.1, rfl⟩
    calc ‖r.frame p‖ ≤ ‖r.frame p - l p.1‖ + ‖l p.1‖ := norm_le_norm_sub_add _ _
      _ ≤ |C| + (|C| + K) := by
        have : ‖l p.1‖ ≤ ‖r.frame (p.1, ((σ : ℤ) : ℝ) * R) - l p.1‖ +
            ‖r.frame (p.1, ((σ : ℤ) : ℝ) * R)‖ := by
          simpa [norm_sub_rev, add_comm] using
            norm_le_norm_sub_add (l p.1) (r.frame (p.1, ((σ : ℤ) : ℝ) * R))
        linarith
  obtain ⟨K₁, R₁, hK₁⟩ := hbd 1 _ hend₁
  obtain ⟨K₀, R₀, hK₀⟩ := hbd (-1) _ hend₀
  obtain ⟨δ, hδ, C, hC⟩ := hξb 0
  have hv0 : ∀ p ∈ strip, R₁ ≤ p.2 ∨ R₀ ≤ -p.2 →
      ‖v p‖ ≤ (|K₀| + |K₁|) * (|C| * Real.exp (-δ * |p.2|)) := by
    intro p hp hor
    have hF : ‖r.frame p‖ ≤ |K₀| + |K₁| := by
      rcases hor with h | h
      · exact (hK₁ p hp (by simpa using h)).trans
          (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _))
      · exact (hK₀ p hp (by simpa using h)).trans
          (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _))
    have hξn := hC p hp
    rw [norm_iteratedFDerivWithin_zero] at hξn
    calc ‖v p‖ ≤ ‖η p 0‖ := by simpa [hv, Real.norm_eq_abs] using Complex.abs_re_le_norm (η p 0)
      _ ≤ ‖η p‖ := norm_le_pi_norm _ _
      _ ≤ ‖r.frame p‖ * ‖ξ p‖ := (r.frame p).le_opNorm _
      _ ≤ _ := mul_le_mul hF (hξn.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.exp_pos _).le)) (norm_nonneg _) (by positivity)
  let I₀ : ℝ := ∫ p in Icc ((0 : ℝ), (-1 : ℝ)) (1, 1), ρ p * h p
  have hnn : ∀ p ∈ strip, 0 ≤ ρ p * h p := fun p _ => by
    by_cases hb : p ∈ Metric.ball p₀ ε
    · exact mul_nonneg ρ.nonneg (hball p hb).2.1.le
    · simp [hρ0 p hb]
  have hI₀ : 0 < I₀ := by
    have hint : IntegrableOn (fun p => ρ p * h p) (Icc ((0 : ℝ), (-1 : ℝ)) (1, 1)) :=
      ((ρ.continuous.continuousOn.mul hhc).mono fun p hp =>
        ⟨⟨hp.1.1, hp.2.1⟩, trivial⟩).integrableOn_Icc
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
    · exact (ae_restrict_mem measurableSet_Icc).mono fun p hp => hnn p ⟨⟨hp.1.1, hp.2.1⟩, trivial⟩
    · refine lt_of_lt_of_le (Metric.measure_ball_pos volume p₀ (by positivity : 0 < ε / 4))
        (measure_mono fun p hp => ?_)
      have hb := hball p (Metric.ball_subset_ball (by linarith) hp)
      have h2 := abs_lt.1 hb.2.2
      refine ⟨?_, ⟨hb.1.1.1, h2.1.le⟩, hb.1.1.2, h2.2.le⟩
      simp only [Function.mem_support]
      rw [ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp), one_mul]
      exact hb.2.1.ne'
  have key : ∀ R : ℝ, 1 ≤ R → R₀ ≤ R → R₁ ≤ R →
      I₀ ≤ 2 * ((|K₀| + |K₁|) * (|C| * Real.exp (-δ * R))) := by
    intro R h1 hR0 hR1
    have hsub : Icc ((0 : ℝ), -R) (1, R) ⊆ strip := fun p hp => ⟨⟨hp.1.1, hp.2.1⟩, trivial⟩
    have hηc := hηd.continuousOn.mono hsub
    have hopen : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-R) R, HasFDerivAt η (fderivWithin ℝ η strip p) p :=
      fun p hp => have hn := strip_mem_nhds ⟨hp.1, trivial⟩
        (hηd.differentiableOn (by simp) p (mem_of_mem_nhds hn)).hasFDerivWithinAt.hasFDerivAt hn
    have hGc : ContinuousOn (fun p => u' p (1, 0) + v' p (0, 1)) strip :=
      (ρ.continuous.continuousOn.mul hhc).congr hdiv
    have hdiv2 := integral_divergence_prod_Icc_of_hasFDerivAt_of_le u v u' v' (0, -R) (1, R)
      ⟨zero_le_one, by linarith⟩
      ((Complex.imCLM.comp P).continuous.comp_continuousOn hηc)
      ((Complex.reCLM.comp P).continuous.comp_continuousOn hηc)
      (fun p hp => (Complex.imCLM.comp P).hasFDerivAt.comp p (hopen p hp))
      (fun p hp => (Complex.reCLM.comp P).hasFDerivAt.comp p (hopen p hp))
      (hGc.mono hsub).integrableOn_Icc
    have hu0 : ∀ t, u (0, t) = 0 ∧ u (1, t) = 0 := fun t =>
      ⟨tangentVectors_subset _ ((hedge t).2 ▸ mem_image_of_mem _ (hξe t).1) 0,
        tangentVectors_subset _ ((hedge t).1 ▸ mem_image_of_mem _ (hξe t).2) 0⟩
    simp only [fun t => (hu0 t).1, fun t => (hu0 t).2, intervalIntegral.integral_zero, add_zero,
      sub_zero] at hdiv2
    have hle : I₀ ≤ ∫ p in Icc ((0 : ℝ), -R) (1, R), u' p (1, 0) + v' p (0, 1) := by
      rw [setIntegral_congr_fun measurableSet_Icc (fun p hp => hdiv (hsub hp))]
      refine setIntegral_mono_set ((ρ.continuous.continuousOn.mul hhc).mono hsub).integrableOn_Icc
        ((ae_restrict_mem measurableSet_Icc).mono fun p hp => hnn p (hsub hp)) ?_
      exact LE.le.eventuallyLE
        (Icc_subset_Icc ⟨le_rfl, by linarith⟩ ⟨le_rfl, h1⟩)
    have hb : ∀ t, t = R ∨ t = -R → ‖∫ s in (0 : ℝ)..1, v (s, t)‖ ≤
        (|K₀| + |K₁|) * (|C| * Real.exp (-δ * R)) := by
      intro t ht
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (|K₀| + |K₁|) * (|C| * Real.exp (-δ * R))) fun s hs => ?_).trans (le_of_eq (by simp))
      rw [uIoc_of_le zero_le_one] at hs
      refine (hv0 (s, t) ⟨Ioc_subset_Icc_self hs, trivial⟩ ?_).trans (le_of_eq ?_)
      · rcases ht with rfl | rfl
        · exact Or.inl hR1
        · exact Or.inr (by simpa using hR0)
      · rcases ht with rfl | rfl <;> simp [abs_of_nonneg (zero_le_one.trans h1)]
    rw [hdiv2] at hle
    have := hb R (Or.inl rfl)
    have := hb (-R) (Or.inr rfl)
    simp only [Real.norm_eq_abs, abs_le] at *
    linarith
  have hlim : Tendsto (fun R : ℝ => 2 * ((|K₀| + |K₁|) * (|C| * Real.exp (-δ * R)))) atTop
      (𝓝 0) := by
    have := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul |C|).const_mul
        (|K₀| + |K₁|) |>.const_mul 2
    simpa using this
  obtain ⟨R, hR⟩ := ((hlim.eventually (gt_mem_nhds hI₀)).and
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop R₀).and (eventually_ge_atTop R₁)))).exists
  exact absurd (key R hR.2.1 hR.2.2.1 hR.2.2.2) (not_le.2 hR.1)

/-- Every vector of the plane with real entries is the velocity of a curve in the real axis. -/
theorem realVectors_subset :
    realVectors 1 ⊆ tangentVectors realAxisTorus (0 : Fin 1 → ℂ) := by
  intro v hv
  refine ⟨fun τ : ℝ => τ • v,
    contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const), ?_, zero_smul ℝ v, ?_⟩
  · rintro _ ⟨τ, rfl⟩
    exact ⟨τ • v, fun k => by simp [hv k], rfl⟩
  · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) (fun τ : ℝ => τ • v) 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) = v
    rw [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun ((hasFDerivAt_id (0 : ℝ)).smul_const v).fderiv (1 : ℝ)).trans
      (by simp)

/-- The constant disk at the origin of the plane joins the origin to itself on the real axis. -/
theorem isWhitneyDisk_const :
    IsWhitneyDisk realAxisTorus realAxisTorus (0 : Fin 1 → ℂ) 0 (ContinuousMap.const _ 0) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => ⟨0, fun _ => Complex.zero_im, rfl⟩,
    fun _ _ _ => ⟨0, fun _ => Complex.zero_im, rfl⟩⟩

/-- The class of the constant disk at the origin, both curves being the real axis. -/
def lineClass : WhitneyClass realAxisTorus realAxisTorus (0 : Fin 1 → ℂ) 0 :=
  Quot.mk _ ⟨_, isWhitneyDisk_const⟩

/-- The constant disk is a holomorphic disk of its class. -/
theorem const_mem_moduliSpace :
    ContinuousMap.const _ 0 ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus
      realAxisTorus (0 : Fin 1 → ℂ) 0 lineClass :=
  ⟨isAlmostComplexPath_standardStructure, isWhitneyDisk_const, rfl,
    PlaneModel.isHolomorphicDisk_constDisk _ _⟩

/-- A holomorphic disk from the origin to itself with boundary on the real axis is zero. -/
theorem eq_zero_of_isHolomorphicDisk {U : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk realAxisTorus realAxisTorus (0 : Fin 1 → ℂ) 0 U)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure U) :
    ∀ z, U z = 0 := by
  rw [← planeDisk_eval U] at hU hh
  obtain ⟨h1, -, h3, h4⟩ := isWhitneyDisk_planeDisk_iff.1 hU
  set u : C(Metric.closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => U z 0, by fun_prop⟩
  have key := eqOn_const_of_im_eq_zero_of_norm_eq_one (continuousOn_diskExtension u)
    ((isHolomorphicDisk_planeDisk_iff _).1 hh) fun z hz => by
      rw [diskExtension_of_mem u (mem_closedBall_zero_iff.2 hz.le)]
      rcases le_total 0 z.re with h | h
      · exact h3 _ hz h
      · exact h4 _ hz h
  have hI : (-Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h0 : diskExtension u 0 = 0 := by
    rw [← key _ hI, diskExtension_of_mem u hI]
    exact h1 _ rfl
  intro z
  funext k
  rw [Subsingleton.elim k 0]
  have := key _ z.2
  rw [h0, diskExtension_of_mem u z.2] at this
  exact this

/-- At every disk of the class of the constant one the linearised equation has a frame and a
potential: the standard frame and zero. -/
theorem exists_isLinearization {U : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : U ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus realAxisTorus
      (0 : Fin 1 → ℂ) 0 lineClass) :
    ∃ r : StripRep 1 (Fin 1 → ℂ), r.IsOver lineClass ∧
      (∀ p ∈ strip, r.map p = diskExtension U (stripPoint p)) ∧
        r.IsLinearization standardStructure := by
  obtain ⟨-, hW, hq, hh⟩ := hU
  have hU0 : ∀ z, diskExtension U z = 0 := fun z => by
    unfold diskExtension
    split <;> exact eq_zero_of_isHolomorphicDisk hW hh _
  let one : (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ := ContinuousLinearMap.id ℝ _
  let r : StripRep 1 (Fin 1 → ℂ) := (fun _ => 0, fun _ => one, fun _ => one, fun _ => 0)
  have hchart : ∀ z p, r.frameInChart z p = one := fun z p => by
    simp [StripRep.frameInChart, chartAt_self_eq]
    exact ContinuousLinearMap.id_comp _
  have hend : ∀ σ, r.HasEnd (0 : Fin 1 → ℂ) σ := fun σ => by
    have hc : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F) (l : ℝ → F),
        (∀ q, f q = l q.1) → ConvergesAtEnd f l σ := fun F _ _ f l h n =>
      ⟨1, one_pos, 0, 0, fun p _ _ => by simp [h]⟩
    refine ⟨fun _ => one, fun _ => one, fun _ _ => ⟨rfl, rfl⟩, contDiffOn_const,
      ⟨0, fun _ _ _ => by simp [chartAt_self_eq]⟩, hc _ _ _ fun _ => rfl,
      hc _ _ _ fun p => hchart 0 p, hc _ _ _ fun _ => ?_⟩
    simp [StripRep.potential, r]
  refine ⟨r, ⟨⟨U, hW, hq, fun p _ => (hU0 _).symm⟩, fun _ _ => ⟨rfl, rfl⟩, ?_,
    contDiffOn_const, fun t => ⟨?_, ?_⟩, hend _, hend _⟩, fun p _ => (hU0 _).symm, ?_⟩
  · refine ContMDiff.contMDiffOn fun a => ?_
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_const, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contDiff_snd.contMDiff.contMDiffAt
  iterate 2
    exact (image_id _).trans (realVectors_subset.antisymm (tangentVectors_subset _))
  · intro ξ _ p hp
    have hps : p ∈ strip := mem_of_mem_nhds (strip_mem_nhds hp)
    simp only [StripRep.operator, if_pos hps, hchart]
    rw [fderivWithin_of_mem_nhds (strip_mem_nhds hp)]
    simp [r, one, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential]
    rfl

end StripObstruction
end HeegaardFloer
