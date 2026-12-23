/-
The infinitesimal gauge action on configurations is the derivative of the gauge action.
-/
import Canon.Lemmas.FurtherNotions.MonopoleHessian
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Minimiser

/-!
# The derivative of the gauge action

The gauge transformations `exp (i s f)` of a smooth function `f` move a configuration along a curve
of configurations.  Its derivative at `s = 0` is the value at `f` of the operator `G` of
`FurtherNotions.MonopoleHessian`.

## Main results

* `FurtherNotions.MonopoleHessian.hasDerivAt_pairIncl_of_gaugeCarries`: the derivative in `L²`.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.MonopoleHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The derivatives of the gauge transformation `exp (i s f)` along a frame. -/
theorem frameDeriv_phase {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (s : ℝ) (i : Fin 3) (x : M) :
    frameDeriv e i (fun y => Complex.exp ((s * f y : ℝ) * Complex.I)) x =
      Complex.exp ((s * f x : ℝ) * Complex.I) * ((s * frameDeriv e i f x : ℝ) * Complex.I) := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((s * t : ℝ) * Complex.I))
      (Complex.exp ((s * f x : ℝ) * Complex.I) * ((s : ℂ) * Complex.I)) (f x) := by
    have h2 : HasDerivAt (fun t : ℝ => ((s * t : ℝ) : ℂ) * Complex.I) ((s : ℂ) * Complex.I)
        (f x) := by
      simpa using ((hasDerivAt_id (f x)).const_mul s).ofReal_comp.mul_const Complex.I
    exact h2.cexp
  have h4 := (h1.hasFDerivAt.hasMFDerivAt.comp x
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  change mfderiv I 𝓘(ℝ, ℂ) ((fun t : ℝ => Complex.exp ((s * t : ℝ) * Complex.I)) ∘ f) x (e i x) = _
  rw [h4]
  change frameDeriv e i f x • (Complex.exp ((s * f x : ℝ) * Complex.I) * ((s : ℂ) * Complex.I)) = _
  rw [Complex.real_smul]
  push_cast
  ring

omit [CompactSpace M] in
/-- The image of a configuration under the gauge transformation `exp (i s f)`. -/
theorem values_of_gaugeCarries [SigmaCompactSpace M] {he : IsLocalFrameOn I E ∞ e univ}
    {c c' : Configuration he} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {s : ℝ}
    (h : GaugeCarries he u (fun x => Complex.exp ((s * f x : ℝ) * Complex.I)) c c') :
    ∀ᵐ x ∂frameVolume e, (c'.1 x).1 =
      (spinorSMul (direction he u x) (Complex.exp (-((s * f x : ℝ) * Complex.I))) (c.1 x).1.1,
        (c.1 x).1.2 + (2 * s) • fun i => frameDeriv e i f x) := by
  obtain ⟨-, -, dγ, hdγ, h⟩ := h
  have hγ : ContMDiff I 𝓘(ℝ, ℂ) 1 fun x => Complex.exp ((s * f x : ℝ) * Complex.I) :=
    (show ContDiff ℝ 1 fun t : ℝ => Complex.exp ((s * t : ℝ) * Complex.I) from
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp).contMDiff.comp (hf.of_le (by simp))
  filter_upwards [h, ae_all_iff.2 fun i =>
    (hdγ i).ae_eq (isWeakFrameDeriv_frameDeriv he i hγ)] with x hx hdx
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [hx.1, ← Complex.exp_neg]
  · rw [hx.2 i, hdx i, frameDeriv_phase hf, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
    simp [mul_assoc]

variable (hE : finrank ℝ E = 3) {he : IsLocalFrameOn I E ∞ e univ}
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  {c : Configuration he}

/-- **The operator `G` is the derivative of the gauge action**: the curve of the images of a
configuration under the gauge transformations `exp (i s f)` has the derivative `G f` at `s = 0`. -/
theorem hasDerivAt_pairIncl_of_gaugeCarries {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {J : ↥(frameSobolevJets ℝ he)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = (f x, fun i => frameDeriv e i f x))
    {c' : ℝ → Configuration he} (hc' : ∀ s : ℝ,
      GaugeCarries he u (fun x => Complex.exp ((s * f x : ℝ) * Complex.I)) c (c' s)) :
    HasDerivAt (fun s => pairIncl he (c' s)) (gaugeDirection hE he hu c J) 0 := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |f x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range hf.continuous).isBounded.exists_norm_le
    exact ⟨C, fun x => hC _ ⟨x, rfl⟩⟩
  have h0 : pairIncl he (c' 0) = pairIncl he c := by
    refine Lp.ext ?_
    filter_upwards [coeFn_pairIncl he (c' 0), coeFn_pairIncl he c,
      values_of_gaugeCarries hf (hc' 0)] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [spinorSMul]
  have hb : ∀ s : ℝ, ‖pairIncl he (c' s) - pairIncl he c - s • gaugeDirection hE he hu c J‖ ≤
      3 * C ^ 2 * ‖pairIncl he c‖ * ‖s ^ 2‖ := fun s => by
    have h : ‖pairIncl he (c' s) - pairIncl he c - s • gaugeDirection hE he hu c J‖ ≤
        3 * (s * C) ^ 2 * ‖pairIncl he c‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (pairIncl he (c' s) - pairIncl he c)
          (s • gaugeDirection hE he hu c J), Lp.coeFn_sub (pairIncl he (c' s)) (pairIncl he c),
        Lp.coeFn_smul s (gaugeDirection hE he hu c J), coeFn_pairIncl he (c' s),
        coeFn_pairIncl he c, values_of_gaugeCarries hf (hc' s),
        coeFn_gaugeDirection hE he hu c J, hJ] with x h1 h2 h3 h4 h5 h6 h7 h8
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6, h7, h8]
      have hv : (spinorSMul (direction he u x) (Complex.exp (-((s * f x : ℝ) * Complex.I)))
            (c.1 x).1.1, (c.1 x).1.2 + (2 * s) • fun i => frameDeriv e i f x) - (c.1 x).1 -
          s • (-(f x • spinorSMul (direction he u x) Complex.I (c.1 x).1.1),
            (2 : ℝ) • fun i => frameDeriv e i f x) =
          (spinorSMul (direction he u x) (Complex.exp (-((s * f x : ℝ) * Complex.I)))
            (c.1 x).1.1 - (c.1 x).1.1 - (s * f x) • ((c.1 x).1.1 * imQ (direction he u x)), 0) := by
        refine Prod.ext ?_ ?_
        · simp [spinorSMul_I, mul_smul]
        · simp [smul_smul, mul_comm s]
      rw [← map_sub, ← map_smul, ← map_sub, hv]
      have h9 := Cylinder.norm_phase_sub_linear_le (direction_sq_add_sq_add_sq he u (hu.2 x))
        (s * f x) 0 (c.1 x).1.1
      rw [zero_add, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
        show spinorSMul (direction he u x) 1 (c.1 x).1.1 = (c.1 x).1.1 by simp [spinorSMul]] at h9
      refine (Eq.trans_le (by simp [pairEquiv]) h9).trans
        (mul_le_mul ?_ (WithLp.norm_fst_le _ (pairEquiv (c.1 x).1)) (norm_nonneg _) (by positivity))
      rw [mul_pow, mul_pow, ← sq_abs (f x)]
      gcongr
      exact hC x
    refine h.trans_eq ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
    ring
  rw [hasDerivAt_iff_isLittleO, h0]
  simp only [sub_zero]
  exact (Asymptotics.isBigO_of_le' _ hb).trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)

end FurtherNotions.MonopoleHessian
