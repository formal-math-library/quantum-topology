/-
Solutions of equations of Cauchy-Riemann type on a punctured surface are of class L²_1.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Gap
import Canon.Lemmas.FloerApplications.Taubes.Surface.Closable
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareIntegrable
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareOperator
import Canon.Lemmas.FloerApplications.Taubes.Surface.Vanishing
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Solutions of class `L²_1`

The height of a punctured surface is an exhaustion with bounded derivatives, and the derivative of a
function with compact support has the norm of its complex antilinear part.  So a smooth function is
of class `L²_1` if it and `df(X) + i df(iX)` are square integrable.  The smooth functions on which
the operators `f ↦ df(X) + i df(iX) + T f` act have this property if the values decay, because then
they decay themselves.

## Main results

* `FarFloer.Taubes.norm_jetGradient`: the norm of the derivative.
* `FarFloer.Taubes.IsHeight.isExhaustion`: the exhaustion.
* `FarFloer.Taubes.exists_isJet_of_memLp_dbar`: functions of class `L²_1`.
* `FarFloer.Taubes.IsSurfacePotential.exists_isBigO`: solutions decay.
* `FarFloer.Taubes.IsSurfacePotential.exists_isJet`,
  `FarFloer.Taubes.IsSurfacePotential.exists_jetValue_ae_eq`: solutions are of class `L²_1`.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (IsExhaustion)
open scoped ComplexConjugate ContDiff Manifold Topology ENNReal InnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ}
  {p : v.Domain}

/-- Near a puncture the coordinate of the end has the sign of the end. -/
theorem eventually_abs_re_endCoordinate [T1Space v.Domain] (p : v.Domain) (s : ℤˣ) :
    ∀ᶠ z in 𝓝[≠] p, |(endCoordinate v p s z).re| = (s : ℤ) * (endCoordinate v p s z).re := by
  filter_upwards [(tendsto_re_endCoordinate p s).eventually_ge_atTop 0] with z hz
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hz
  · simpa using hz

/-- Exponentials of the distance along an end. -/
theorem eventuallyEq_exp_abs_re [T1Space v.Domain] (p : v.Domain) (s : ℤˣ) (c : ℝ) :
    (fun z => Real.exp (-((s : ℤ) * c) * (endCoordinate v p s z).re)) =ᶠ[𝓝[≠] p]
      fun z => Real.exp (-c * |(endCoordinate v p s z).re|) := by
  filter_upwards [eventually_abs_re_endCoordinate p s] with z hz
  rw [hz]
  ring_nf

/-- The functions on which the operators act grow less than every exponential. -/
theorem isBigO_exp_abs_of_mem_surfaceFields [T1Space v.Domain] (hf : f ∈ surfaceFields v σ)
    (hp : p ∈ v.punctures) {ε : ℝ} (hε : 0 < ε) :
    f =O[𝓝[≠] p] fun z => Real.exp (ε * |(endCoordinate v p (σ p) z).re|) := by
  obtain ⟨c, hc, h1⟩ : ∃ c ≤ ε, f =O[𝓝[≠] p]
      fun z => Real.exp (c * (σ p * (endCoordinate v p (σ p) z).re)) := by
    rcases Int.units_eq_one_or (σ p) with h | h
    · obtain ⟨δ, hδ, h1⟩ := (hf.2.2 p hp).1 h
      exact ⟨-δ, neg_le_iff_add_nonneg.2 (add_nonneg hε.le hδ.le), by simpa [h] using h1⟩
    · exact ⟨ε, le_rfl, by simpa [h] using (hf.2.2 p hp).2 h ε hε⟩
  refine h1.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_abs_re_endCoordinate p (σ p)] with z hz
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← hz]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

private theorem norm_sq_eq_integral {Y W : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (f : Lp W 2 μ) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem integrable_norm_sq {Y W : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (f : Lp W 2 μ) :
    Integrable (fun z => ‖f z‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

/-- **The derivative has the norm of its half.** -/
theorem norm_jetGradient (J : SobolevField hX) :
    ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetGradient J‖ =
      ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 J‖ := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  have h1 : ‖F.diracOperator ![.id ℝ ℂ, mulI] 0 J‖ ^ 2 +
      ‖F.diracOperator ![.id ℝ ℂ, -mulI] 0 J‖ ^ 2 = 2 * ‖F.jetGradient J‖ ^ 2 := by
    rw [norm_sq_eq_integral, norm_sq_eq_integral, norm_sq_eq_integral, ← integral_const_mul,
      ← integral_add (integrable_norm_sq _) (integrable_norm_sq _)]
    refine integral_congr_ae ?_
    filter_upwards [MetricBundle.coeFn_diracOperator_zero (γ := ![.id ℝ ℂ, mulI]) J,
      MetricBundle.coeFn_diracOperator_zero (γ := ![.id ℝ ℂ, -mulI]) J] with z h1 h2
    rw [h1, h2, PiLp.norm_sq_eq_of_L2]
    have h3 (a b : ℂ) : ‖a + mulI b‖ ^ 2 + ‖a + -mulI b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have h4 : mulI b = I * b := rfl
      have h5 := parallelogram_law_with_norm ℝ a (I * b)
      rw [norm_mul, norm_I, one_mul] at h5
      rw [h4, ← sub_eq_add_neg]
      exact h5
    simpa [Fin.sum_univ_two] using h3 (F.jetGradient J z 0) (F.jetGradient J z 1)
  rw [← norm_dbar_eq_norm_del hX J] at h1
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  linarith

include hX in
/-- **The height of a punctured surface is an exhaustion.** -/
theorem IsHeight.isExhaustion [CompactSpace v.Domain] {N : v.Domain → ℝ}
    (hN : IsHeight v σ (fun p => (σ p : ℤ)) N) :
    IsExhaustion (surfaceFrame X) fun z : surface v => N z where
  contMDiff := fun z => contMDiffAt_subtype_iff.2
    (hN.contMDiffOn.contMDiffAt (isOpen_punctured.mem_nhds z.2))
  isCompact_le R := by
    have h1 : IsClosed {z | z ∈ v.interior ∧ N z ≤ R} := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
      by_cases hzi : z ∈ v.interior
      · filter_upwards [(hN.contMDiffOn.continuousOn.continuousAt
          (isOpen_punctured.mem_nhds hzi)).eventually_const_lt
            (not_le.1 fun h => hz ⟨hzi, h⟩)] with w hw h
        exact hw.not_ge h.2
      · have hzp : z ∈ v.punctures := not_not.1 hzi
        have h2 : Tendsto N (𝓝[≠] z) atTop := (tendsto_re_endCoordinate z (σ z)).congr'
          ((hN.eventually_eq z hzp).mono fun w hw => hw.symm)
        filter_upwards [eventually_nhdsWithin_iff.1 (h2.eventually_gt_atTop R)] with w hw h
        exact (hw fun e => hzi (e ▸ h.1)).not_ge h.2
    refine Subtype.isCompact_iff.2 ((congrArg IsCompact ?_).mpr h1.isCompact)
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨w.2, hw⟩, fun hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩⟩
  exists_bound := by
    have hNc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (N z : ℂ)) v.interior :=
      ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hN.contMDiffOn
    obtain ⟨C, hC⟩ := exists_norm_le_of_punctures (contMDiffOn_surfaceOperator (T := 0)
      (fun _ => exists_isCoordinate hX) contMDiffOn_const hNc).continuousOn fun p hp =>
        ⟨1, (hN.eventually_surfaceOperator hX hp).mono fun z hz => by
          rw [hz, norm_mul, norm_conj, norm_endTurn, mul_one]
          rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h]⟩
    refine ⟨C, fun z i => ?_⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z : surface v => N z) z :=
      contMDiffAt_subtype_iff.2 (hN.contMDiffOn.contMDiffAt (isOpen_punctured.mem_nhds z.2))
    have h2 (i : Fin 2) : frameDeriv (surfaceFrame X) i (fun z : surface v => (N z : ℂ)) z =
        (frameDeriv (surfaceFrame X) i (fun z : surface v => N z) z : ℝ) :=
      frameDeriv_clm_apply (surfaceFrame X) i ofRealCLM (h1.mdifferentiableAt (by simp))
    have h3 := hC z
    rw [surfaceOperator_eq_frameDeriv (ofRealCLM.contMDiff.contMDiffAt.comp z h1), h2, h2] at h3
    simp only [Pi.zero_apply, zero_apply, add_zero] at h3
    revert i
    rw [Fin.forall_fin_two]
    refine ⟨le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans h3),
      le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans h3)⟩ <;> simp

/-- **Functions of class `L²_1`**: it is enough that one half of the derivative is square
integrable. -/
theorem exists_isJet_of_memLp_dbar {τ : surface v → ℝ} (hτ : IsExhaustion (surfaceFrame X) τ)
    {w : surface v → ℂ} (hw : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w)
    (h0 : MemLp w 2 (surfaceMetric hX).volume)
    (h1 : MemLp (fun z => frameDeriv (surfaceFrame X) 0 w z + I * frameDeriv (surfaceFrame X) 1 w z)
      2 (surfaceMetric hX).volume) :
    ∃ K : SobolevField hX, (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet K.1 w := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  have hs : F.IsSmooth w := MetricBundle.isSmooth_trivial.2 hw
  refine MetricBundle.exists_isJet_of_memLp hτ hs h0
    ⟨hs.stronglyMeasurable_gradient.aestronglyMeasurable, ?_⟩
  obtain ⟨ψ, C, hC, -, -, hc, hb, hψ0, hψ1⟩ := hτ.exists_cutoffs
  have hb' (n : ℕ) (z : surface v) (i : Fin 2) :
      |frameDeriv (surfaceFrame X) i (fun y => ψ n (τ y)) z| ≤ C :=
    ((hb n z).2 i).trans (div_le_self hC (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have h2 (n : ℕ) : eLpNorm (F.gradient fun z => ψ n (τ z) • w z) 2 (surfaceMetric hX).volume ≤
      eLpNorm (fun z => frameDeriv (surfaceFrame X) 0 w z +
        I * frameDeriv (surfaceFrame X) 1 w z) 2 (surfaceMetric hX).volume +
          ENNReal.ofReal (2 * C) * eLpNorm w 2 (surfaceMetric hX).volume := by
    obtain ⟨J, hJ⟩ := MetricBundle.IsSmooth.exists_isJet (hs.smul (hc n).contMDiff)
      ((hτ.hasCompactSupport_comp (hψ0 n)).smul_right (f' := w))
    have h3 : eLpNorm (F.gradient fun z => ψ n (τ z) • w z) 2 (surfaceMetric hX).volume =
        eLpNorm (F.diracOperator ![.id ℝ ℂ, mulI] 0 J) 2 (surfaceMetric hX).volume := by
      rw [← eLpNorm_congr_ae hJ.snd_ae_eq, ← Lp.enorm_def, ← Lp.enorm_def]
      exact enorm_eq_iff_norm_eq.2 (norm_jetGradient hX J)
    set e := surfaceFrame X
    have h4 : F.diracOperator ![.id ℝ ℂ, mulI] 0 J =ᵐ[(surfaceMetric hX).volume] fun z =>
        (ψ n (τ z) : ℂ) * (frameDeriv e 0 w z + I * frameDeriv e 1 w z) +
          (frameDeriv e 0 (fun y => ψ n (τ y)) z + I * frameDeriv e 1 (fun y => ψ n (τ y)) z) *
            w z := by
      filter_upwards [hJ.coeFn_diracOperator ![.id ℝ ℂ, mulI]] with z hz
      have h5 (i : Fin 2) : F.deriv i (fun y => ψ n (τ y) • w y) z =
          frameDeriv e i (fun y => ψ n (τ y)) z • w z + ψ n (τ z) • frameDeriv e i w z :=
        (MetricBundle.deriv_smul ((hc n).contMDiff.mdifferentiableAt (by simp))
          (hs.isDiffAt z)).trans (congrArg (_ + ψ n (τ z) • ·) (MetricBundle.deriv_trivial i w z))
      have h6 (p : ℂ) : mulI p = I * p := rfl
      rw [hz, Fin.sum_univ_two, h5, h5]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.id_apply, h6,
        real_smul]
      ring
    rw [h3, eLpNorm_congr_ae h4]
    refine (eLpNorm_add_le ?_ ?_ one_le_two).trans (add_le_add ?_ ?_)
    · exact (continuous_ofReal.comp (hc n).contMDiff.continuous).aestronglyMeasurable.mul h1.1
    · have h5 (i : Fin 2) : Continuous fun z => ((frameDeriv e i (fun y => ψ n (τ y)) z : ℝ) : ℂ) :=
        continuous_ofReal.comp (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
          (isLocalFrameOn_surfaceFrame hX) i) (hc n).contMDiff).continuous
      exact (((h5 0).add (continuous_const.mul (h5 1))).mul hw.continuous).aestronglyMeasurable
    · refine eLpNorm_mono_ae (ae_of_all _ fun z => ?_)
      rw [norm_mul, norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n z).1
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun z => ?_) 2
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, two_mul]
      exact add_le_add (hb' n z 0) (hb' n z 1)
  refine ((Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => ?_) _ (ae_of_all _ fun z => ?_)).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall h2).frequently)).trans_lt ?_
  · exact (hs.smul (hc n).contMDiff).stronglyMeasurable_gradient.aestronglyMeasurable
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (τ z)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h3 := hτ.comp_eventuallyEq_one (hψ1 n) (x := z)
      (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn))
    have h4 : ψ n (τ z) = 1 := h3.self_of_nhds
    rw [MetricBundle.gradient_smul ((hc n).contMDiff.mdifferentiableAt (by simp)) (hs.isDiffAt z),
      (surfaceMetric hX).tensorDeriv_eq_zero h3, h4]
    simp
    rfl
  · exact ENNReal.add_lt_top.2 ⟨h1.2, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h0.2⟩

include hX in
/-- **Solutions decay** at an end if their right-hand sides do, unless they grow exponentially. -/
theorem IsSurfacePotential.exists_isBigO (hT : IsSurfacePotential v σ l T A)
    (hp : p ∈ v.punctures) (hA : IsNondegeneratePotential (A p))
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior)
    (hfp : ∀ ε > 0, f =O[𝓝[≠] p] fun z => Real.exp (ε * |(endCoordinate v p (σ p) z).re|))
    (hg : ∃ δ > 0, surfaceOperator v X T f =O[𝓝[≠] p]
      fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|)) :
    ∃ δ > 0, f =O[𝓝[≠] p] fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) := by
  have h1 (c : ℝ) := eventuallyEq_exp_abs_re p (σ p) c
  obtain ⟨δ, hδ, h2⟩ := hg
  have hS := hT.isSymmetricLoop p hp
  obtain ⟨ε, hε, h3⟩ := exists_nondegenerate_sub hS.contDiff hS.periodic hS.inner_apply
  obtain ⟨m, hm, hmε, hmδ⟩ : ∃ m > 0, m ≤ ε ∧ m ≤ δ :=
    ⟨min ε δ, lt_min hε hδ, min_le_left _ _, min_le_right _ _⟩
  have h4 (c : ℝ) : ((σ p : ℤ) : ℝ) * (σ p * c) = c := by
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  refine ⟨m, hm, (isBigO_exp_of_surfaceOperator (a := σ p * -m) (b := σ p * m) hX hp hS
    (hT.tendsto p hp) (by rw [h4, h4]; exact neg_le_self hm.le) (fun c hc => ?_) hf
      ((hfp m hm).congr' .rfl (by simpa using (h1 (-m)).symm))
        (IsBigO.congr' (h2.trans (IsBigO.of_bound 1 (.of_forall fun z => ?_))) .rfl
          (h1 m).symm)).congr' .rfl (h1 m)⟩
  · by_cases hc0 : c = 0
    · have h6 : (fun t => A p t - c • ContinuousLinearMap.id ℝ ℂ) = A p := funext fun t =>
        ContinuousLinearMap.ext fun w => by simp [hc0]
      exact (congrArg IsNondegeneratePotential h6).mpr hA
    · have h6 : c ∈ uIcc (-m) m := by
        rcases Int.units_eq_one_or (σ p) with h | h
        · simpa [h] using hc
        · rw [uIcc_comm]
          simpa [h] using hc
      rw [uIcc_of_le (neg_le_self hm.le)] at h6
      exact h3 c hc0 ((abs_le.2 h6).trans hmε)
  · rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hmδ) (abs_nonneg _))

variable [CompactSpace v.Domain] (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))

include hT hA

/-- **Official solutions are of class `L²_1`.** -/
theorem IsSurfacePotential.exists_isJet (hf : f ∈ surfaceFields v σ)
    (hg : ∀ p ∈ v.punctures, ∃ δ > 0, surfaceOperator v X T f =O[𝓝[≠] p]
      fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|)) : ∃ K : SobolevField hX,
        (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet K.1 fun z => f z := by
  obtain ⟨N, hN⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hs (z : surface v) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : surface v => f z) z :=
    contMDiffAt_subtype_iff.2 (hf.2.1.contMDiffAt (isOpen_punctured.mem_nhds z.2))
  obtain ⟨C, hC⟩ := hT.exists_norm_le
  have h1 (p : v.Domain) (hp : p ∈ v.punctures) := hT.exists_isBigO hX hp (hA p hp)
    hf.2.1 (fun _ => isBigO_exp_abs_of_mem_surfaceFields hf hp) (hg p hp)
  have h2 (p : v.Domain) (hp : p ∈ v.punctures) : ∃ δ > 0, surfaceOperator v X 0 f =O[𝓝[≠] p]
      fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) := by
    obtain ⟨δ, hδ, h2⟩ := h1 p hp
    obtain ⟨ε, hε, h3⟩ := hg p hp
    have h4 {a b : ℝ} (h : b ≤ a) : (fun z => Real.exp (-a * |(endCoordinate v p (σ p) z).re|))
        =O[𝓝[≠] p] fun z => Real.exp (-b * |(endCoordinate v p (σ p) z).re|) :=
      IsBigO.of_bound 1 (.of_forall fun z => by
        rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg h) (abs_nonneg _)))
    have h5 : (fun z => T z (f z)) =O[𝓝[≠] p] f :=
      IsBigO.of_bound C (.of_forall fun z => (T z).le_of_opNorm_le (hC z) _)
    refine ⟨min δ ε, lt_min hδ hε, ((h3.trans (h4 (min_le_right _ _))).sub
      (h5.trans (h2.trans (h4 (min_le_left _ _))))).congr' ?_ .rfl⟩
    filter_upwards [eventually_mem_interior p] with z hz
    rw [surfaceOperator_eq_add T hz, add_sub_cancel_right]
  refine exists_isJet_of_memLp_dbar hX (hN.isExhaustion hX) hs
    (memLp_of_isBigO hX hf.2.1.continuousOn h1) ((memLp_congr_ae (ae_of_all _ fun z => ?_)).1
      (memLp_of_isBigO hX (f := surfaceOperator v X 0 f) (contMDiffOn_surfaceOperator
        (fun _ => exists_isCoordinate hX) contMDiffOn_const hf.2.1).continuousOn h2))
  rw [surfaceOperator_eq_frameDeriv (hs z)]
  simp

/-- **Official solutions are square integrable**, with their derivatives. -/
theorem IsSurfacePotential.exists_jetValue_ae_eq (hf : f ∈ surfaceFields v σ)
    (hg : ∀ p ∈ v.punctures, ∃ δ > 0, surfaceOperator v X T f =O[𝓝[≠] p]
      fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|)) : ∃ K : SobolevField hX,
        (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K =ᵐ[(surfaceMetric hX).volume]
          fun z => f z :=
  (hT.exists_isJet hX hA hf hg).imp fun _ hK => hK.fst_ae_eq

end FarFloer.Taubes
