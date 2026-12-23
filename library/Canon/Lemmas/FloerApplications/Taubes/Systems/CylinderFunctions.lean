/-
Functions on the cylinder over the circle of length one as periodic functions.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CylinderSpace
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.SquareBound
import Canon.Lemmas.FloerApplications.Taubes.Surface.CircleLoops
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndCylinders
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm
import Canon.Lemmas.FloerApplications.Taubes.Systems.Basic
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.ExponentialIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SmoothSolutions

/-!
# Functions on the cylinder over the circle

A function on the cylinder over the circle of length one is a function of `s` and `t` with period
one in `t`.  A smooth function is of class `L²_1` if it and its image under an operator
`∂/∂s + i ∂/∂t + a` are square integrable, and a function of class `L²_1` with a smooth image is
smooth.  It is bounded if its image is.

## Main results

* `FarFloer.Taubes.contMDiff_onCylinder`, `FarFloer.Taubes.isPeriodicField_comp_exp`: periodic
  functions are functions on the cylinder.
* `FarFloer.Taubes.exists_periodicMap_eq`: functions of class `L²_1`.
* `FarFloer.Taubes.exists_of_periodicMap_ae_eq`: regularity.
* `FarFloer.Taubes.exists_norm_le_of_memLp`: bounds.
-/

open Complex EmbeddedContact.Ends Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section Smooth

variable {V : Type*} {f : ℝ × ℝ → V}

/-- The value of a periodic function at a point of the cylinder. -/
theorem onCylinder_exp (hf : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ) :
    onCylinder f (s, Circle.exp (2 * Real.pi * t)) = f (s, t) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * t)))
  have h : Periodic (fun t => f (s, t)) 1 := hf s
  have h1 := h.int_mul m t
  rw [mul_one] at h1
  refine Eq.trans (congrArg (fun t => f (s, t)) ?_) h1
  rw [hm]
  field_simp

/-- Smooth periodic functions are smooth functions on the cylinder. -/
theorem contMDiff_onCylinder [NormedAddCommGroup V] [NormedSpace ℝ V] (hf : ContDiff ℝ ∞ f)
    (hp : ∀ s t, f (s, t + 1) = f (s, t)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, V) ∞ (onCylinder f) := by
  refine isLocalDiffeomorph_circularPoint.contMDiff_of_comp circularPoint_surjective ?_
  have h : onCylinder f ∘ circularPoint = fun ζ : ℂ => f (ζ.re, ζ.im) :=
    funext fun ζ => onCylinder_exp hp _ _
  rw [h]
  exact (hf.comp (reCLM.contDiff.prodMk imCLM.contDiff)).contMDiff

end Smooth

variable {w : ℝ × Circle → ℂ} (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ w)

include hw in
/-- Smooth functions on the cylinder as periodic functions. -/
theorem isPeriodicField_comp_exp :
    IsPeriodicField fun s t => w (s, Circle.exp (2 * Real.pi * t)) where
  smooth := by
    refine (hw.comp (f := fun q : ℝ × ℝ => (q.1, Circle.exp (2 * Real.pi * q.2))) ?_).contDiff
    exact contDiff_fst.contMDiff.prodMk
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_snd).contMDiff)
  periodic s t := by
    simp only [mul_add, mul_one]
    rw [Circle.periodic_exp]

include hw in
/-- The derivative of type `(0, 1)`. -/
theorem dbarField_comp_exp (s t : ℝ) :
    dbarField (fun s t => w (s, Circle.exp (2 * Real.pi * t))) s t =
      frameDeriv circleMetric.cylinder.frame 0 w (s, Circle.exp (2 * Real.pi * t)) +
        I * frameDeriv circleMetric.cylinder.frame 1 w (s, Circle.exp (2 * Real.pi * t)) := by
  have h1 := hw.mdifferentiableAt (x := (s, Circle.exp (2 * Real.pi * t))) (by simp)
  let u : SmoothSection circleBundle := .mk _ (fun z => w (s, z)) (MetricBundle.isSmooth_trivial.2
    (hw.comp (contMDiff_const.prodMk contMDiff_id)))
  have h2 := loopDeriv_sectionLoop u t
  rw [MetricBundle.deriv_trivial] at h2
  exact congrArg₂ (fun a b => a + I * b) (frameDeriv_cylinderFrame_zero h1).symm
    (h2.trans (frameDeriv_cylinderFrame_succ h1 0).symm)

include hw in
/-- Square means over the circles. -/
theorem integral_norm_loop_sq (h2 : MemLp w 2 circleMetric.cylinder.volume) :
    Integrable (fun s => ‖(isPeriodicField_comp_exp hw).loop s‖ ^ 2) ∧
      ∫ s, ‖(isPeriodicField_comp_exp hw).loop s‖ ^ 2 =
        ∫ p, ‖w p‖ ^ 2 ∂circleMetric.cylinder.volume := by
  have h1 := (memLp_two_iff_integrable_sq_norm h2.1).1 h2
  rw [circleMetric.volume_cylinder] at h1 ⊢
  have h3 (s : ℝ) : ∫ z, ‖w (s, z)‖ ^ 2 ∂circleMetric.volume =
      ‖(isPeriodicField_comp_exp hw).loop s‖ ^ 2 :=
    (integral_circleMetric (f := fun z => ‖w (s, z)‖ ^ 2)
      ((hw.continuous.comp (.prodMk_right s)).norm.pow 2)).trans
        (IsPeriodicField.norm_loop_sq (isPeriodicField_comp_exp hw) s).symm
  simp only [← h3]
  exact ⟨h1.integral_prod_left, (integral_prod _ h1).symm⟩

/-- Functions that decay exponentially are square integrable. -/
theorem memLp_of_norm_le (hw : Continuous w) {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p, ‖w p‖ ≤ C * Real.exp (-δ * |p.1|)) : MemLp w 2 circleMetric.cylinder.volume := by
  have h1 : MemLp (fun p : ℝ × Circle => Real.exp (-δ * |p.1|)) 2 circleMetric.cylinder.volume := by
    rw [circleMetric.volume_cylinder]
    refine MemLp.comp_fst (f := fun t : ℝ => Real.exp (-δ * |t|)) ((memLp_two_iff_integrable_sq
      (by fun_prop)).2 ?_) circleMetric.volume
    refine (integrable_exp_neg_mul_abs (mul_pos two_pos hδ)).congr (.of_forall fun t => ?_)
    beta_reduce
    rw [← Real.exp_nat_mul]
    ring_nf
  exact (h1.const_mul C).mono' hw.aestronglyMeasurable (.of_forall h)

variable {a : ℝ × ℝ → ℂ →L[ℝ] ℂ} {g : ℝ × Circle → ℂ}

include hw in
/-- The operator `∂/∂s + i ∂/∂t + a` on smooth functions on the cylinder. -/
theorem cylinderOperator_comp_exp (ha : ∀ s t, a (s, t + 1) = a (s, t)) (s t : ℝ) :
    cylinderOperator (fun s t => a (s, t)) (fun s t => w (s, Circle.exp (2 * Real.pi * t))) s t =
      frameDeriv circleMetric.cylinder.frame 0 w (s, Circle.exp (2 * Real.pi * t)) +
        I * frameDeriv circleMetric.cylinder.frame 1 w (s, Circle.exp (2 * Real.pi * t)) +
          onCylinder a (s, Circle.exp (2 * Real.pi * t)) (w (s, Circle.exp (2 * Real.pi * t))) := by
  rw [cylinderOperator_eq_dbarField, dbarField_comp_exp hw, onCylinder_exp ha]

/-- The operator on functions of class `L²_1`. -/
theorem coeFn_periodicMap (ha : MemLp (onCylinder a) ∞ circleMetric.cylinder.volume)
    (K : CylinderSobolev) : periodicMap a K =ᵐ[circleMetric.cylinder.volume] fun p =>
      (MetricBundle.trivial circleMetric.cylinder ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 K p +
        onCylinder a p ((MetricBundle.trivial circleMetric.cylinder ℂ).jetValue K p) := by
  rw [periodicMap, dif_pos ha, MetricBundle.diracOperator_eq_add]
  exact (Lp.coeFn_add _ _).trans (.add .rfl (coeFn_fieldMulL ha _))

include hw in
/-- **Functions of class `L²_1`**: a smooth function is one if it and its image are square
integrable. -/
theorem exists_periodicMap_eq (ha : MemLp (onCylinder a) ∞ circleMetric.cylinder.volume)
    (h0 : MemLp w 2 circleMetric.cylinder.volume) (h1 : MemLp g 2 circleMetric.cylinder.volume)
    (h : ∀ p, frameDeriv circleMetric.cylinder.frame 0 w p +
      I * frameDeriv circleMetric.cylinder.frame 1 w p + onCylinder a p (w p) = g p) :
    ∃ K : CylinderSobolev, (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue K = h0.toLp ∧
      periodicMap a K = h1.toLp := by
  set F := MetricBundle.trivial circleMetric.cylinder ℂ
  obtain ⟨τ, hτ⟩ := circleMetric.exists_isEndSystem_cylinder
  have h2 := isParallel_circleMetric.cylinder.isParallelSymbol ![.id ℝ ℂ, mulI]
  have h3 := h2.isWeakSolution (MetricBundle.isSmooth_trivial.2 hw)
  have h4 (p : ℝ × Circle) : ∑ i, (![.id ℝ ℂ, mulI] : Fin 2 → ℂ →L[ℝ] ℂ) i (F.deriv i w p) =
      g p - onCylinder a p (w p) := by
    rw [← h, add_sub_cancel_right]
    simp only [F, MetricBundle.deriv_trivial]
    exact Fin.sum_univ_two _
  rw [funext h4] at h3
  have h5 : MemLp (fun p => onCylinder a p (w p)) 2 circleMetric.cylinder.volume :=
    (Lp.memLp (fieldMulL _ _ ha h0.toLp)).ae_eq ((coeFn_fieldMulL ha _).trans
      (h0.coeFn_toLp.mono fun p hp => congrArg _ hp))
  obtain ⟨K, hK, hK'⟩ := h3.exists_jet h2 isDiracSymbol_surface hτ.isExhaustion (N := 0)
    ⟨le_rfl, fun u hu i j z => by
      rw [MetricBundle.extDeriv_gradient_trivial (MetricBundle.isSmooth_trivial.1 hu z)]
      simp⟩ h0 (h1.sub h5)
  refine ⟨K, hK, Lp.ext ?_⟩
  filter_upwards [coeFn_periodicMap ha K, h0.coeFn_toLp, h1.coeFn_toLp, (h1.sub h5).coeFn_toLp]
    with p h6 h7 h8 h9
  rw [h6, hK', hK, h7, h8]
  exact (congrArg (· + _) h9).trans (sub_add_cancel _ _)

/-- **Regularity**: a function of class `L²_1` with a smooth image is smooth. -/
theorem exists_of_periodicMap_ae_eq (ha : ContDiff ℝ ∞ a) (hap : ∀ s t, a (s, t + 1) = a (s, t))
    (ha' : MemLp (onCylinder a) ∞ circleMetric.cylinder.volume)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ g) {K : CylinderSobolev}
    (hK : periodicMap a K =ᵐ[circleMetric.cylinder.volume] g) :
    ∃ w : ℝ × Circle → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ w ∧
      (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue K =ᵐ[circleMetric.cylinder.volume] w ∧
      ∀ p, frameDeriv circleMetric.cylinder.frame 0 w p +
        I * frameDeriv circleMetric.cylinder.frame 1 w p + onCylinder a p (w p) = g p := by
  have hP := isParallel_circleMetric.cylinder
  have h1 := hK
  rw [periodicMap, dif_pos ha'] at h1
  obtain ⟨w, hw⟩ := hP.exists_isJet isDiracSymbol_surface (contMDiff_onCylinder ha hap) ha' hg h1
  have h2 := MetricBundle.isSmooth_trivial.1 hw.isSmooth
  have h3 (i : Fin 2) : Continuous (frameDeriv circleMetric.cylinder.frame i w) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hP.isLocalFrameOn i)
      h2).continuous
  have h4 : Continuous fun p => frameDeriv circleMetric.cylinder.frame 0 w p +
      I * frameDeriv circleMetric.cylinder.frame 1 w p + onCylinder a p (w p) :=
    ((h3 0).add (continuous_const.mul (h3 1))).add
      ((contMDiff_onCylinder ha hap).continuous.clm_apply h2.continuous)
  refine ⟨w, h2, hw.fst_ae_eq, congrFun
    ((h4.ae_eq_iff_eq circleMetric.cylinder.volume hg.continuous).1 ?_)⟩
  filter_upwards [hK, coeFn_periodicMap ha' K, hw.coeFn_diracOperator ![.id ℝ ℂ, mulI],
    hw.fst_ae_eq] with p h5 h6 h7 h8
  rw [← h5, h6, h7, Fin.sum_univ_two, MetricBundle.deriv_trivial, MetricBundle.deriv_trivial]
  exact congrArg (fun z => _ + onCylinder a p z) h8.symm

include hw in
/-- **Square integrable functions with bounded images are bounded.** -/
theorem exists_norm_le_of_memLp (h0 : MemLp w 2 circleMetric.cylinder.volume) {C D : ℝ}
    (hC : ∀ p, ‖onCylinder a p‖ ≤ C)
    (hD : ∀ p, ‖frameDeriv circleMetric.cylinder.frame 0 w p +
      I * frameDeriv circleMetric.cylinder.frame 1 w p + onCylinder a p (w p)‖ ≤ D) :
    ∃ E, ∀ p, ‖w p‖ ≤ E := by
  have hu := isPeriodicField_comp_exp hw
  obtain ⟨h1, h2⟩ := integral_norm_loop_sq hw h0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 1))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD (0, 1))
  obtain ⟨K, hK⟩ := exists_norm_le_of_integral hC0
  set N := ∫ p, ‖w p‖ ^ 2 ∂circleMetric.cylinder.volume
  refine ⟨K * (D + √N), fun p => ?_⟩
  obtain ⟨ζ, rfl⟩ := circularPoint_surjective p
  refine hK hu (σ := ζ.re) (by positivity) (fun s _ t => ?_) ?_ ζ.im
  · rw [dbarField_comp_exp hw]
    set q : ℝ × Circle := (s, Circle.exp (2 * Real.pi * t))
    have h3 := norm_sub_le (frameDeriv circleMetric.cylinder.frame 0 w q +
      I * frameDeriv circleMetric.cylinder.frame 1 w q + onCylinder a q (w q))
        (onCylinder a q (w q))
    rw [add_sub_cancel_right] at h3
    linarith [hD q, (onCylinder a q).le_of_opNorm_le (hC q) (w q), Real.sqrt_nonneg N]
  · refine (setIntegral_le_integral h1 (ae_of_all _ fun s => sq_nonneg _)).trans ?_
    have hN : 0 ≤ N := integral_nonneg fun p => sq_nonneg _
    rw [h2]
    nlinarith [Real.sq_sqrt hN, Real.sqrt_nonneg N]

end FarFloer.Taubes
