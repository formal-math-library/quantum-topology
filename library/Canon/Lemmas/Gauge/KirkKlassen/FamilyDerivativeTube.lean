/-
The derivative of the Chern–Simons functional at a normal form in a tube.
-/
import Canon.Lemmas.Gauge.KirkKlassen.ClosedVariation
import Canon.Lemmas.Gauge.KirkKlassen.TubeForms
import Canon.Lemmas.Gauge.KirkKlassen.TubeIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The derivative at a normal form

Let connections on a closed three-manifold depend smoothly on a parameter `x` and be the normal
form of the angles `α x`, `β x` in a tube.  Where the curvature vanishes outside the tube of
radius `1 / 2`, the derivative of the Chern–Simons functional is `2 α dβ`: only the tube
contributes to the integral of `trace (Ȧ ∧ F)`, and there `Ȧ ∧ F` is `dv ∧ d (χ du)` times
`α dβ`.

## Main results

* `Gauge.setIntegral_closedBall_deriv_comp_normSq`: the integral over a disc of a radial
  derivative.
* `Gauge.fderiv_chernSimons_re_of_tubeNormalForm`: the derivative.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- The integral over a disc of `f' (|w|²)` is `π (f (R²) - f 0)`. -/
theorem setIntegral_closedBall_deriv_comp_normSq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫ w in Metric.closedBall (0 : ℂ) R, deriv f (Complex.normSq w) =
      Real.pi * (f (R ^ 2) - f 0) := by
  set h : ℝ → ℝ := (Iic R).indicator fun r => r * deriv f (r ^ 2)
  have hpol : ∀ p ∈ polarCoord.target,
      p.1 • (Metric.closedBall (0 : ℂ) R).indicator (fun w => deriv f (Complex.normSq w))
        (Complex.polarCoord.symm p) = h p.1 * 1 := by
    intro p hp
    rw [polarCoord_target] at hp
    have hp0 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp0]
    simp only [indicator, mem_closedBall_zero_iff, hn, mem_Iic, h, Complex.normSq_eq_norm_sq,
      smul_eq_mul, mul_one]
    split_ifs <;> simp
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet hpol,
    polarCoord_target, Measure.volume_eq_prod, setIntegral_prod_mul h (fun _ : ℝ => (1 : ℝ)),
    setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul,
    setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hR]
  have hd : ∀ r ∈ uIcc (0 : ℝ) R, HasDerivAt (fun r => f (r ^ 2) / 2) (r * deriv f (r ^ 2)) r := by
    intro r _
    refine (((hf.differentiable (by simp) (r ^ 2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)).div_const
      2).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul ((hf.continuous_deriv (by simp)).comp (continuous_pow 2))
      ).intervalIntegrable _ _)]
  ring_nf

/-- The function whose derivative is the density of `d (χ du)`. -/
def turnPrimitive (r : ℝ) : ℝ := r * turnWeight r

/-- It is smooth. -/
theorem contDiff_turnPrimitive : ContDiff ℝ ∞ turnPrimitive := contDiff_id.mul contDiff_turnWeight

/-- The trace of the square of the generator. -/
theorem trace_turnGenerator_mul : traceCLM 2 (turnGenerator * turnGenerator) =
    ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) := by
  rw [traceCLM_apply, turnGenerator, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_smul, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp
  linear_combination (8 * (Real.pi : ℂ) ^ 2) * Complex.I_sq

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- The derivative along a vector of a coefficient of the normal form in the coordinates of the
tube. -/
theorem hasFDerivAt_normalCoeff (a b : ℝ) (p u : ℝ × ℂ) :
    ∃ L : (ℝ × ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      HasFDerivAt (fun q : ℝ × ℂ => (a * (turnWeight (Complex.normSq q.2) / (2 * Real.pi) *
        (starRingEnd ℂ q.2 * u.2).im) + b * (-u.1 / (2 * Real.pi))) • turnGenerator) L p ∧
      ∀ v : ℝ × ℂ, L v = (a / (2 * Real.pi) *
        (deriv turnWeight (Complex.normSq p.2) * (2 * (p.2.re * v.2.re + p.2.im * v.2.im)) *
            (p.2.re * u.2.im - p.2.im * u.2.re) +
          turnWeight (Complex.normSq p.2) * (v.2.re * u.2.im - v.2.im * u.2.re))) •
        turnGenerator := by
  set P : (ℝ × ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) with hP
  set Q : (ℝ × ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) with hQ
  have hsq : HasFDerivAt (fun q : ℝ × ℂ => q.2.re * q.2.re + q.2.im * q.2.im) _ p :=
    (P.hasFDerivAt.mul P.hasFDerivAt).add (Q.hasFDerivAt.mul Q.hasFDerivAt)
  have hk : HasFDerivAt (fun q : ℝ × ℂ => turnWeight (q.2.re * q.2.re + q.2.im * q.2.im)) _ p :=
    ((contDiff_turnWeight.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p hsq)
  have hc : HasFDerivAt (fun q : ℝ × ℂ => q.2.re * u.2.im - q.2.im * u.2.re) _ p :=
    (P.hasFDerivAt.mul_const u.2.im).sub (Q.hasFDerivAt.mul_const u.2.re)
  have h := ((((hk.mul hc).const_mul (a / (2 * Real.pi))).add_const
    (b * (-u.1 / (2 * Real.pi)))).smul_const turnGenerator).congr_of_eventuallyEq
    (f₁ := fun q : ℝ × ℂ => (a * (turnWeight (Complex.normSq q.2) / (2 * Real.pi) *
      (starRingEnd ℂ q.2 * u.2).im) + b * (-u.1 / (2 * Real.pi))) • turnGenerator)
    (Eventually.of_forall fun q => by
      simp [Complex.normSq_apply, Complex.mul_im]
      ring_nf)
  refine ⟨_, h, fun v => ?_⟩
  simp [P, Q, Complex.normSq_apply]
  ring_nf

/-- **The derivative at a normal form.** -/
theorem fderiv_chernSimons_re_of_tubeNormalForm
    (oY : Manifold.Orientation (𝓡 3) Y) (T : Knot.Tube K) (hT : T.PreservesOrientation oY)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (hU : IsOpen U) (A : V → Connection (𝓡 3) Y (specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ y₀ : Y, ContDiffOn ℝ ∞
      (fun p : V × EuclideanSpace ℝ (Fin 3) => Manifold.formInChartB (𝓡 3) y₀ (A p.1).toFun p.2)
      (U ×ˢ (extChartAt (𝓡 3) y₀).target))
    (α β : V →L[ℝ] ℝ)
    (hin : ∀ x ∈ U, ∀ s w, ‖w‖ < 3 / 5 →
      A x (T 0 (s, w)) = tubeNormalForm T (α x) (β x) (T 0 (s, w)))
    {x : V} (hx : x ∈ U)
    (hout : ∀ y, (∀ s w, T 0 (s, w) = y → 1 / 2 < ‖w‖) → (A x).curvature y = 0) :
    fderiv ℝ (fun x => (chernSimons oY (A x)).re) x = (2 * α x) • β := by
  have hE : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  have hTs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff' 0
  set D := fun p => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p with hD
  ext v
  set η := wedgeOne (𝓡 3) (mulForm (traceCLM 2)) (variationForm A x v) (A x).curvature
  have hηs : IsSmoothForm (𝓡 3) η :=
    isSmoothForm_trace_wedge_curvature _ (isSmoothForm_variationForm hU hA hx v)
  have hcs : DifferentiableAt ℝ (fun q => chernSimons oY (A q)) x :=
    ((contDiffOn_chernSimons hU hA oY hE).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hre : fderiv ℝ (fun q => (chernSimons oY (A q)).re) x v =
      (fderiv ℝ (fun q => chernSimons oY (A q)) x v).re :=
    congrArg (fun L : V →L[ℝ] ℝ => L v) (Complex.reCLM.hasFDerivAt.comp x hcs.hasFDerivAt).fderiv
  rw [hre, fderiv_chernSimons hU hA oY hE hx v]
  have hsupp : ∀ y ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)), η y = 0 := by
    intro y hy
    have h0 : (A x).curvature y = 0 := hout y fun s w he => not_le.1 fun hw =>
      hy ⟨(s, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, he⟩
    ext u
    rw [wedgeOne_apply]
    simp [h0]
  -- the two factors in the coordinates of the tube
  have hval : ∀ q : ℝ × ℂ, ‖q.2‖ < 3 / 5 → ∀ u : ℝ × ℂ, A x (T 0 q) ![D q u] =
      (α x * (turnWeight (Complex.normSq q.2) / (2 * Real.pi) * (starRingEnd ℂ q.2 * u.2).im) +
        β x * (-u.1 / (2 * Real.pi))) • turnGenerator := fun q hq u => by
    rw [hin x hx q.1 q.2 hq]
    exact tubeNormalForm_mfderiv T _ _ (hq.trans (by norm_num)) u
  have hvar : ∀ q : ℝ × ℂ, ‖q.2‖ < 3 / 5 → ∀ u : ℝ × ℂ, variationForm A x v (T 0 q) ![D q u] =
      (α v * (turnWeight (Complex.normSq q.2) / (2 * Real.pi) * (starRingEnd ℂ q.2 * u.2).im) +
        β v * (-u.1 / (2 * Real.pi))) • turnGenerator := by
    intro q hq u
    set c := turnWeight (Complex.normSq q.2) / (2 * Real.pi) * (starRingEnd ℂ q.2 * u.2).im
    set d := -u.1 / (2 * Real.pi)
    have h1 := ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin 2) (Fin 2) ℂ) ![D q u]).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasLineDerivAt_variationForm hU hA (T 0 q) hx v))
    have h2 : HasDerivAt (fun t : ℝ => (α (x + t • v) * c + β (x + t • v) * d) • turnGenerator)
        ((α v * c + β v * d) • turnGenerator) 0 := by
      have hl : ∀ L : V →L[ℝ] ℝ, HasDerivAt (fun t : ℝ => L (x + t • v)) (L v) 0 := fun L =>
        (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)).congr_deriv (by simp)
      exact (((hl α).mul_const c).add ((hl β).mul_const d)).smul_const _
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).eventually_mem (hU.mem_nhds hx)
    filter_upwards [hev] with t ht
    show A (x + t • v) (T 0 q) ![D q u] = _
    rw [hin _ ht q.1 q.2 hq]
    exact tubeNormalForm_mfderiv T _ _ (hq.trans (by norm_num)) u
  have hcurv : ∀ p : ℝ × ℂ, ‖p.2‖ < 3 / 5 → ∀ u u' : ℝ × ℂ,
      ∀ L L' : (ℝ × ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      HasFDerivAt (fun q : ℝ × ℂ => (α x * (turnWeight (Complex.normSq q.2) / (2 * Real.pi) *
        (starRingEnd ℂ q.2 * u.2).im) + β x * (-u.1 / (2 * Real.pi))) • turnGenerator) L p →
      HasFDerivAt (fun q : ℝ × ℂ => (α x * (turnWeight (Complex.normSq q.2) / (2 * Real.pi) *
        (starRingEnd ℂ q.2 * u'.2).im) + β x * (-u'.1 / (2 * Real.pi))) • turnGenerator) L' p →
      (A x).curvature (T 0 p) ![D p u, D p u'] = L' u - L u' := by
    intro p hp u u' L L' hL hL'
    set γ : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (A x).toFun
    have hev : ∀ᶠ q in 𝓝 p, ‖q.2‖ < 3 / 5 :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp
    have hγ : ∀ q w, γ q ![w] = A x (T 0 q) ![D q w] := fun q w => by
      refine congrArg (A x (T 0 q)) (funext fun i => ?_)
      fin_cases i
      rfl
    have hγd : DifferentiableAt ℝ γ p := by
      have h := (contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun q => hTs q)
        ((A x).smooth'.contDiffWithinAt (T 0 p))).differentiableWithinAt (by simp)
      rw [formInChart_modelSpace, ModelWithCorners.range_eq_univ] at h
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h
      exact differentiableWithinAt_univ.1 h
    have hpull := extDeriv_pullback_apply (Eventually.of_forall fun q => hTs q)
      ((A x).smooth'.differentiableWithinAt (T 0 p))
    have hd : _root_.extDeriv γ p ![u, u'] = L' u - L u' := by
      rw [← extDerivWithin_univ, extDerivWithin_one_apply hγd.differentiableWithinAt
        uniqueDiffWithinAt_univ, fderivWithin_univ]
      have hap : ∀ w (M : (ℝ × ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
          HasFDerivAt (fun q : ℝ × ℂ => (α x * (turnWeight (Complex.normSq q.2) / (2 * Real.pi) *
            (starRingEnd ℂ q.2 * w.2).im) + β x * (-w.1 / (2 * Real.pi))) • turnGenerator) M p →
          ∀ z, fderiv ℝ γ p z ![w] = M z := fun w M hM z => by
        have h1 := (ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) (Matrix (Fin 2) (Fin 2) ℂ)
          ![w]).hasFDerivAt.comp p hγd.hasFDerivAt
        exact congrArg (fun N : (ℝ × ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => N z)
          (h1.unique (hM.congr_of_eventuallyEq
            (hev.mono fun q hq => (hγ q w).trans (hval q hq w))))
      rw [hap u' L' hL' u, hap u L hL u']
    rw [← congrFun (extDeriv_self (E := ℝ × ℂ) (k := 1) γ) p, hpull] at hd
    rw [Connection.curvature]
    show Manifold.extDeriv (𝓡 3) (A x).toFun (T 0 p) ![D p u, D p u'] +
      wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ _) (A x).toFun (A x).toFun (T 0 p)
        ![D p u, D p u'] = _
    have h0 : wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ _) (A x).toFun (A x).toFun (T 0 p)
        ![D p u, D p u'] = 0 := by
      rw [wedgeOne_apply_one, ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply']
      rw [show (A x).toFun (T 0 p) ![D p u] = _ from hval p hp u,
        show (A x).toFun (T 0 p) ![D p u'] = _ from hval p hp u', Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_comm, sub_self]
    rw [h0, add_zero, ← hd]
    show _ = Manifold.extDeriv (𝓡 3) (A x).toFun (T 0 p) fun i => D p (![u, u'] i)
    congr 1
    funext i
    fin_cases i <;> rfl
  have hdensity : ∀ p ∈ Ico (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2),
      η (T 0 p) ![D p (1, 0), D p (0, 1), D p (0, Complex.I)] =
        ((4 * α x * β v * deriv turnPrimitive (Complex.normSq p.2) : ℝ) : ℂ) := by
    intro p hp
    have hp' : ‖p.2‖ < 3 / 5 := (mem_closedBall_zero_iff.1 hp.2).trans_lt (by norm_num)
    obtain ⟨L0, h0, hL0⟩ := hasFDerivAt_normalCoeff (α x) (β x) p (1, 0)
    obtain ⟨L1, h1, hL1⟩ := hasFDerivAt_normalCoeff (α x) (β x) p (0, 1)
    obtain ⟨L2, h2, hL2⟩ := hasFDerivAt_normalCoeff (α x) (β x) p (0, Complex.I)
    have hw : η (T 0 p) ![D p (1, 0), D p (0, 1), D p (0, Complex.I)] =
        mulForm (traceCLM 2) (variationForm A x v (T 0 p) ![D p (1, 0)])
            ((A x).curvature (T 0 p) ![D p (0, 1), D p (0, Complex.I)]) -
          mulForm (traceCLM 2) (variationForm A x v (T 0 p) ![D p (0, 1)])
            ((A x).curvature (T 0 p) ![D p (1, 0), D p (0, Complex.I)]) +
          mulForm (traceCLM 2) (variationForm A x v (T 0 p) ![D p (0, Complex.I)])
            ((A x).curvature (T 0 p) ![D p (1, 0), D p (0, 1)]) :=
      ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two _ _ _ _ _ _
    rw [hw, hvar p hp', hvar p hp', hvar p hp', hcurv p hp' _ _ L1 L2 h1 h2,
      hcurv p hp' _ _ L0 L2 h0 h2, hcurv p hp' _ _ L0 L1 h0 h1]
    have hg : mulForm (traceCLM 2) turnGenerator turnGenerator =
        ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) := (mulForm_apply _ _ _).trans trace_turnGenerator_mul
    simp only [hL0, hL1, hL2, ← sub_smul, map_smul, smul_apply, hg]
    have hder : deriv turnPrimitive (Complex.normSq p.2) = turnWeight (Complex.normSq p.2) +
        Complex.normSq p.2 * deriv turnWeight (Complex.normSq p.2) := by
      refine HasDerivAt.deriv ?_
      exact ((hasDerivAt_id (Complex.normSq p.2)).mul
        (contDiff_turnWeight.differentiable (by simp) _).hasDerivAt).congr_deriv (by simp)
    rw [hder]
    simp [Complex.normSq_apply, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    ring
  rw [integral_eq_setIntegral_tube oY T hT hηs.continuousInCharts hsupp,
    setIntegral_congr_fun (measurableSet_Ico.prod Metric.isClosed_closedBall.measurableSet)
      hdensity, integral_complex_ofReal, Measure.volume_eq_prod]
  have hbox := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℂ))
    (fun _ => (1 : ℝ)) (fun w : ℂ => 4 * α x * β v * deriv turnPrimitive (Complex.normSq w))
    (Ico (0 : ℝ) (2 * Real.pi)) (Metric.closedBall (0 : ℂ) (1 / 2))
  simp only [one_mul] at hbox
  rw [hbox, setIntegral_const, Real.volume_real_Ico_of_le Real.two_pi_pos.le, integral_const_mul,
    setIntegral_closedBall_deriv_comp_normSq contDiff_turnPrimitive (by norm_num)]
  have hfin : turnPrimitive ((1 / 2 : ℝ) ^ 2) - turnPrimitive 0 = 1 := by
    have h1 : Real.smoothTransition ((((1 / 2 : ℝ) ^ 2) - 9 / 100) / (16 / 100)) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    rw [turnPrimitive, turnPrimitive, turnWeight, h1]
    norm_num
  rw [hfin]
  have hc : (1 / (4 * (Real.pi : ℂ) ^ 2)) = ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp
  field_simp

end Gauge
