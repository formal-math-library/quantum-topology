/-
The inequality of Poincaré for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Conditions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.RealForms

/-!
# The inequality of Poincaré for near metrics

One constant serves in the inequality of Poincaré for all metrics of a smooth family near one of
them.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_norm_sq_le_jetGradient`
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n}

omit [ConnectedSpace M] in
/-- The inequality of Poincaré for smooth functions implies that for functions of class `L²_1`. -/
private theorem norm_sq_le_jetGradient_of_smooth [Nonempty M] {C : ℝ}
    (h : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∃ c, ∫ x, (f x - c) ^ 2 ∂T.volume ≤
      C * ∫ x, ‖(trivial T ℝ).gradient f x‖ ^ 2 ∂T.volume)
    {J : (trivial T ℝ).jets} (hJ : ∫ x, (trivial T ℝ).jetValue J x ∂T.volume = 0) :
    ‖(trivial T ℝ).jetValue J‖ ^ 2 ≤ C * ‖(trivial T ℝ).jetGradient J‖ ^ 2 := by
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  have hv : 0 < T.volume.real univ := measureReal_nonneg.lt_of_ne'
    ((measureReal_ne_zero_iff).2 (isOpen_univ.measure_ne_zero _ univ_nonempty))
  let m : (trivial T ℝ).jets →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 MeasurableSet.univ
    (measure_ne_top T.volume univ) (1 : ℝ)) ∘L (trivial T ℝ).jetValue
  have hm (J : (trivial T ℝ).jets) : m J = ∫ x, (trivial T ℝ).jetValue J x ∂T.volume := by
    refine (L2.inner_indicatorConstLp_one _ _ _).trans ?_
    rw [Measure.restrict_univ]
    rfl
  have key := jets_induction (F := trivial T ℝ) (P := fun J => ‖(trivial T ℝ).jetValue J‖ ^ 2 ≤
    C * ‖(trivial T ℝ).jetGradient J‖ ^ 2 + m J ^ 2 / T.volume.real univ)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun J f hc hJ => ?_) J
  · rw [hm, hJ] at key
    simpa using key
  · have hf := isSmooth_trivial.1 hJ.isSmooth
    obtain ⟨c, hc⟩ := h f hf
    have e1 : ‖(trivial T ℝ).jetValue J‖ ^ 2 = _ := norm_sq_eq_integral hJ.fst_ae_eq
    have e2 : ‖(trivial T ℝ).jetGradient J‖ ^ 2 = _ := norm_sq_eq_integral hJ.snd_ae_eq
    have e3 : m J = ∫ x, f x ∂T.volume := (hm J).trans (integral_congr_ae hJ.fst_ae_eq)
    rw [e1, e2, e3]
    have hi : MemLp f 2 T.volume := hJ.isSmooth.memLp 2 (.of_compactSpace _)
    have h1 : ∫ x, (f x - c) ^ 2 ∂T.volume = ∫ x, ‖f x‖ ^ 2 ∂T.volume -
        2 * c * ∫ x, f x ∂T.volume + T.volume.real univ * c ^ 2 := by
      rw [← integral_const_mul, ← smul_eq_mul (T.volume.real univ), ← integral_const,
        ← integral_sub, ← integral_add]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      · exact (hi.integrable_norm_pow two_ne_zero).sub ((hi.integrable one_le_two).const_mul _)
      · exact integrable_const _
      · exact hi.integrable_norm_pow two_ne_zero
      · exact (hi.integrable one_le_two).const_mul _
    have h2 : 2 * c * ∫ x, f x ∂T.volume - T.volume.real univ * c ^ 2 ≤
        (∫ x, f x ∂T.volume) ^ 2 / T.volume.real univ := by
      rw [le_div_iff₀ hv]
      nlinarith [sq_nonneg (∫ x, f x ∂T.volume - c * T.volume.real univ)]
    linarith

/-- Integrals for comparable measures. -/
private theorem integral_le_mul {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {B : ℝ≥0}
    (h : μ ≤ (B : ℝ≥0∞) • ν) {g : X → ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : Integrable g ν) :
    ∫ x, g x ∂μ ≤ B * ∫ x, g x ∂ν := by
  refine (integral_mono_measure h (ae_of_all _ h0) (hg.smul_measure ENNReal.coe_ne_top)).trans_eq ?_
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

/-- **The inequality of Poincaré for the metrics of a smooth family**, near one of them. -/
theorem IsSmoothFamily.exists_norm_sq_le_jetGradient {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {G : P → T.Stretch} (hG : IsSmoothFamily G) (s₀ : P) :
    ∃ C : ℝ≥0, ∀ᶠ s in 𝓝 s₀, ∀ J : (trivial (T.stretch (G s)) ℝ).jets,
      ∫ x, (trivial (T.stretch (G s)) ℝ).jetValue J x ∂(T.stretch (G s)).volume = 0 →
        ‖(trivial (T.stretch (G s)) ℝ).jetValue J‖ ^ 2 ≤
          C * ‖(trivial (T.stretch (G s)) ℝ).jetGradient J‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC0, hC⟩ := T.exists_norm_sq_le_jetGradient
  have h0 : ∀ s, ∀ x ∉ (univ : Set M), (G s).toFun x = 1 := fun _ x hx => absurd (mem_univ x) hx
  obtain ⟨B, hB⟩ := (isFamilyEquiv_trivial (V := ℝ) h0).exists_isJetField hG isCompact_univ h0 s₀
  refine ⟨B * (C.toNNReal * (B * B ^ 2)), hB.mono fun s ⟨h, h'⟩ J hJ =>
    norm_sq_le_jetGradient_of_smooth (fun f hf => ?_) hJ⟩
  set c := (∫ x, f x ∂T.volume) / T.volume.real univ with hc
  refine ⟨c, ?_⟩
  have hu : (trivial T ℝ).IsSmooth fun x => f x - c := isSmooth_trivial.2 (hf.sub contMDiff_const)
  have hg (x : M) : (trivial T ℝ).gradient (fun x => f x - c) x = (trivial T ℝ).gradient f x := by
    ext i
    simp only [gradient_apply, deriv_trivial, sub_eq_add_neg]
    rw [frameDeriv_fun_add T.frame i (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      frameDeriv_fun_const, add_zero]
  obtain ⟨J', hJ'⟩ := hu.exists_isJet (.of_compactSpace _)
  have h1 := hC J' ((integral_congr_ae hJ'.fst_ae_eq).trans (by
    rw [integral_sub (memLp_one_iff_integrable.1 ((isSmooth_trivial.2 hf).memLp 1
      (.of_compactSpace _))) (integrable_const c), integral_const, smul_eq_mul, hc,
      mul_div_cancel₀ _ ((measureReal_ne_zero_iff).2 (isOpen_univ.measure_ne_zero _
        univ_nonempty)), sub_self]))
  have e1 : ‖(trivial T ℝ).jetValue J'‖ ^ 2 = _ := norm_sq_eq_integral hJ'.fst_ae_eq
  have e2 : ‖(trivial T ℝ).jetGradient J'‖ ^ 2 = _ := norm_sq_eq_integral hJ'.snd_ae_eq
  rw [e1, e2] at h1
  simp only [hg, Real.norm_eq_abs, sq_abs] at h1
  have i1 : Integrable (fun x => (f x - c) ^ 2) T.volume := by
    simpa using (hu.memLp 2 (.of_compactSpace _)).integrable_norm_pow two_ne_zero
  have h2 := integral_le_mul h.volume_le (fun x => sq_nonneg (f x - c)) i1
  have i2 := (((isSmooth_trivial (T := T.stretch (G s)).2 hf).memLp_gradient (.of_compactSpace _)
    2).integrable_norm_pow two_ne_zero).const_mul ((B : ℝ) ^ 2)
  have h3 := (integral_mono_of_nonneg (f := fun x => ‖(trivial T ℝ).gradient f x‖ ^ 2)
    (ae_of_all _ fun x => sq_nonneg _) (i2.of_measure_le_smul ENNReal.coe_ne_top h'.volume_le)
      (ae_of_all _ fun x => (pow_le_pow_left₀ (norm_nonneg _) (h'.norm_gradient_trivial_le hf x)
        2).trans_eq (mul_pow _ _ 2))).trans
          (integral_le_mul h'.volume_le (fun x => by positivity) i2)
  rw [integral_const_mul] at h3
  refine h2.trans ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 hC0))
    B.coe_nonneg).trans_eq ?_)
  push_cast
  rw [Real.coe_toNNReal _ hC0]
  ring

end FurtherProofs.InstantonKnot.MetricFrame
