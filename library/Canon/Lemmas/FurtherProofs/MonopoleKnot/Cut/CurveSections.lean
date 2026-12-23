/-
Holonomies along families of curves as sections over the fields on a four-manifold.
-/
import Canon.Lemmas.Analysis.LineSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FrameCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopVolume
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.FieldSections
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Coordinates

/-!
# Holonomies along curves as sections

The integral of the one-form of a field along curves, averaged over a family of curves, changes
under a gauge transformation by the mean of the difference of its arguments at the ends of the
curves.  So its exponential is a section without zeros over the fields.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isSection_exp`: integrals of the one-form over a family
  of points with covectors.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isSection_curves`: integrals along curves.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Topology
open MeasureTheory Set Manifold Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **Integrals of the one-form** over a family of points with covectors. -/
theorem isSection_exp {P : Type*} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
    {q : P → M} (hq : Measurable q) {C : ℝ≥0} (hμ : μ.map q ≤ C • T.volume) {K : Set M}
    (hK : IsCompact K) (hqK : ∀ᵐ p ∂μ, q p ∈ K) {η : P → PiLp 2 fun _ : Fin 4 => ℝ}
    (hη : Measurable η) {B : ℝ} (hB : ∀ᵐ p ∂μ, ‖η p‖ ≤ B) :
    S.IsSection (fun g => Complex.exp ((-∫ p, ⟪η p, gaugeForm T g (q p)⟫ ∂μ : ℝ) * Complex.I))
      fun v => Complex.exp ((∫ p, ⟪η p, (v (q p)).fst⟫ ∂μ : ℝ) * Complex.I) := by
  have hi {a : M → PiLp 2 fun _ : Fin 4 => ℝ} (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) :
      Integrable (fun p => ⟪η p, a (q p)⟫) μ := by
    obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn ha.continuous_norm.continuousOn
    refine Integrable.of_bound (C := B * b) (hη.aestronglyMeasurable.inner
      (ha.stronglyMeasurable.comp_measurable hq).aestronglyMeasurable) ?_
    filter_upwards [hqK, hB] with p h1 h2
    exact (norm_inner_le_norm _ _).trans (mul_le_mul h2 ((le_abs_self _).trans (hb _ h1))
      (norm_nonneg _) ((norm_nonneg _).trans h2))
  have hfst {v : M → PairSpace} (hv : S.pairs.IsSmooth v) :
      (MetricBundle.trivial T ℝ).forms.IsSmooth fun x => (v x).fst :=
    (MetricBundle.isSmooth_prod.1 hv).1
  have hη2 : MemLp η 2 μ := MemLp.of_bound hη.aestronglyMeasurable B hB
  refine ⟨fun {v g} hv hg hg1 => ?_, fun {v} hv => ?_, K, hK, fun v hv ε hε => ?_⟩
  · have h1 : ∫ p, ⟪η p, (gauge T g v (q p)).fst⟫ ∂μ =
        ∫ p, ⟪η p, (v (q p)).fst⟫ ∂μ - ∫ p, ⟪η p, gaugeForm T g (q p)⟫ ∂μ := by
      rw [← integral_sub (hi (hfst hv.1)) (hi (isSmooth_gaugeForm hg hg1))]
      exact integral_congr_ae (ae_of_all _ fun p => inner_sub_right _ _ _)
    rw [h1, ← Complex.exp_add]
    push_cast
    ring_nf
  · obtain ⟨R, hR⟩ := PropertyP.Interior.exists_compLp (p := 2) hq.aemeasurable hμ PairSpace
    let L : S.pairs.jets →L[ℝ] ℝ := innerSL ℝ hη2.toLp ∘L
      (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) _).compLpL 2 μ ∘L R ∘L S.pairs.jetValue
    refine ⟨fun J => Complex.exp ((∫ p, ⟪η p, (v (q p)).fst⟫ ∂μ + L J : ℝ) * Complex.I),
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add L.contDiff)).mul
        contDiff_const).cexp, fun J w hJ => ?_⟩
    refine congrArg (fun r : ℝ => Complex.exp (r * Complex.I)) ?_
    have h1 : L J = ∫ p, ⟪η p, (w (q p)).fst⟫ ∂μ := by
      refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
      filter_upwards [hη2.coeFn_toLp, (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ)
        ℍ[ℝ]).coeFn_compLpL (R (S.pairs.jetValue J)), hR (S.pairs.jetValue J),
        PropertyP.Interior.ae_comp_of_map_le hq.aemeasurable hμ hJ.fst_ae_eq] with p h1 h2 h3 h4
      rw [h1]
      refine congrArg (inner ℝ (η p)) (h2.trans ?_)
      rw [h3]
      exact congrArg WithLp.fst h4
    rw [h1, ← integral_add (hi (hfst hv.1)) (hi (hfst hJ.isSmooth))]
    exact integral_congr_ae (ae_of_all _ fun p => inner_add_right _ _ _)
  · set m := μ.real univ
    have h0 : 0 < |B| * m + 1 := by positivity
    refine ⟨ε / (|B| * m + 1), by positivity, fun v' hv' hx => ?_⟩
    set a := ∫ p, ⟪η p, (v (q p)).fst⟫ ∂μ
    have h1 : ∫ p, ⟪η p, (v' (q p)).fst⟫ ∂μ = a + ∫ p, ⟪η p, (v' (q p) - v (q p)).fst⟫ ∂μ := by
      rw [← integral_add (hi (hfst hv.1)) (hi (hfst (hv'.1.sub hv.1)))]
      refine integral_congr_ae (ae_of_all _ fun p => Eq.trans ?_ (inner_add_right _ _ _))
      exact congrArg (inner ℝ (η p)) (add_sub_cancel (v (q p)).fst _).symm
    have h2 : ‖∫ p, ⟪η p, (v' (q p) - v (q p)).fst⟫ ∂μ‖ ≤ |B| * (ε / (|B| * m + 1)) * m := by
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [hqK, hB] with p h1 h2
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (h2.trans (le_abs_self B))
        ((WithLp.norm_fst_le _ _).trans (hx _ h1).le) (norm_nonneg _) (abs_nonneg B))
    have h3 (r : ℝ) : Complex.exp ((a + r : ℝ) * Complex.I) - Complex.exp (a * Complex.I) =
        Complex.exp (a * Complex.I) * (Complex.exp (Complex.I * r) - 1) := by
      rw [mul_sub, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [h1, h3, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le.trans h2).trans_lt ?_
    rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ h0]
    linarith

end SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℝ × Y → M}

variable (T q) in
/-- The components of the velocity of a family of curves. -/
private def components (p : ℝ × Y) : PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 fun i => T.coeff i (q p) (velocity I q p)

variable (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q)
include hq

private theorem measurable_components [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] :
    Measurable (components T q) := by
  borelize M
  have := T.countable_index
  have hs (k : T.Index) : IsOpen (q ⁻¹' T.source k) := (T.isOpen_source k).preimage hq.continuous
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i =>
    measurable_of_forall_restrict (s := fun k => q ⁻¹' T.source k) (fun k => (hs k).measurableSet)
      (fun p => T.exists_mem_source (q p)) fun k => ?_)
  have h1 (p : q ⁻¹' T.source k) : T.coeff i (q p) (velocity I q p) =
      ∑ l, T.turn k (q p) l i * (T.isLocalFrameOn k).coeff l (q p) (velocity I q p) := by
    have h2 : (T.turn k (q p)).transpose.mulVec ((T.turn k (q p)).mulVec fun m =>
        T.coeff m (q p) (velocity I q p)) = fun m => T.coeff m (q p) (velocity I q p) := by
      rw [Matrix.mulVec_mulVec, T.transpose_mul_turn, Matrix.one_mulVec]
    rw [← congrFun h2 i]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, T.coeff_gauge p.2]
  simp only [h1]
  have h3 : Measurable fun p : q ⁻¹' T.source k => q p :=
    hq.continuous.measurable.comp measurable_subtype_coe
  refine Finset.measurable_fun_sum _ fun l _ => ((T.measurable_turn k l i).comp h3).mul ?_
  exact (ContinuousOn.domRestrict fun p hp =>
    (contDiffAt_coeff_velocity hq hp l).continuousAt.continuousWithinAt).measurable

private theorem exists_norm_components_le [BoundarylessManifold I M] {K : Set (ℝ × Y)}
    (hK : IsCompact K) : ∃ B, ∀ p ∈ K, ‖components T q p‖ ≤ B := by
  obtain ⟨C, hC, h⟩ := exists_mfderiv_eq_sum T hq hK
  let L : (Fin 4 → ℝ) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm
  refine ⟨‖L‖ * (C * ‖((1 : ℝ), (0 : Y))‖), fun p hp => L.le_opNorm_of_le ?_⟩
  obtain ⟨c, hc, hcC⟩ := h p hp (1, 0)
  have h1 : (fun _ i => T.coeff i (q p) (velocity I q p) : Matrix (Fin 4) (Fin 4) ℝ) =
      fun _ i => c i := T.eq_of_sum_smul_frame_eq fun _ => (T.sum_coeff_smul _ _).trans hc
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact (congrArg norm (congrFun (congrFun h1 i) i)).trans_le (hcC i)

omit [FiniteDimensional ℝ E] in
/-- The one-form of a map to the circle along the curves is the derivative of its argument. -/
private theorem inner_components_gaugeForm {g : M → ℂ} (hg : MDifferentiable I 𝓘(ℝ, ℂ) g)
    {φ : ℝ × Y → ℝ} (hφ : Differentiable ℝ φ)
    (hgφ : ∀ p, Complex.exp (φ p * Complex.I) = g (q p)) (p : ℝ × Y) :
    ⟪components T q p, gaugeForm T g (q p)⟫ = deriv (fun t => φ (t, p.2)) p.1 := by
  have h0 : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h1 := ((hg (q p)).hasMFDerivAt.comp p ((hq p).mdifferentiableAt (by simp)).hasMFDerivAt)
    |>.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1 h0
  have h2 : mfderiv I 𝓘(ℝ, ℂ) g (q p) (velocity I q p) =
      ∑ i, T.coeff i (q p) (velocity I q p) • frameDeriv T.frame i g (q p) := by
    refine (congrArg (mfderiv I 𝓘(ℝ, ℂ) g (q p)) (T.sum_coeff_smul _ _).symm).trans ?_
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  have h3 : HasDerivAt (fun t => φ (t, p.2)) (deriv (fun t => φ (t, p.2)) p.1) p.1 :=
    ((hφ _).comp p.1 h0.differentiableAt).hasDerivAt
  have h4 := (h3.ofReal_comp.mul_const Complex.I).cexp.congr_of_eventuallyEq
    (.of_forall fun t => (hgφ (t, p.2)).symm)
  have h5 : ∑ i, T.coeff i (q p) (velocity I q p) • frameDeriv T.frame i g (q p) =
      g (q p) * (deriv (fun t => φ (t, p.2)) p.1 * Complex.I) :=
    h2.symm.trans ((h1.unique h4).trans (congrArg (· * _) (hgφ p)))
  have h6 : g (q p) ≠ 0 := hgφ p ▸ Complex.exp_ne_zero _
  have h7 : ⟪components T q p, gaugeForm T g (q p)⟫ = ((g (q p))⁻¹ *
      ∑ i, T.coeff i (q p) (velocity I q p) • frameDeriv T.frame i g (q p)).im := by
    rw [PiLp.inner_apply, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, Complex.smul_im]
    exact mul_comm _ _
  rw [h7, h5, inv_mul_cancel_left₀ h6]
  simp

omit hq in
/-- **Holonomies along curves** are sections without zeros. -/
theorem SpincBundle.exists_isSection_curves [MeasurableSpace E] [BorelSpace E]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] (S : SpincBundle T)
    {q : ℝ × EuclideanSpace ℝ (Fin 3) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I ∞ q) {a b : ℝ} (hab : a ≤ b)
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsCompact D) (hqD : ∀ p ∈ Icc a b ×ˢ D,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I q p)) (r : ℝ) :
    ∃ ψ θ, (∀ v, ‖θ v‖ = 1) ∧ S.IsSection ψ θ ∧ ∀ g, ContMDiff I 𝓘(ℝ, ℂ) ∞ g →
      (∀ x, ‖g x‖ = 1) → ∃ φ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ, Continuous φ ∧
        (∀ p, Complex.exp (φ p * Complex.I) = g (q p)) ∧
          ψ g = Complex.exp ((r * ∫ y in D, (φ (a, y) - φ (b, y)) : ℝ) * Complex.I) := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 3))).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  have hd : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = finrank ℝ E := by
    have h1 := finrank_eq_card_basis ((T.isLocalFrameOn _).toBasisAt (T.mem_source_index (q 0)))
    rw [show finrank ℝ E = _ from h1]
    simp
  set K := Icc a b ×ˢ D
  have hK : IsCompact K := isCompact_Icc.prod hD
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, -, hC⟩ := exists_map_restrict_le T hq hd hK hqD
  obtain ⟨B, hB⟩ := exists_norm_components_le (T := T) hq hK
  have h1 := S.isSection_exp hq.continuous.measurable hC (hK.image hq.continuous)
    ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun p hp => mem_image_of_mem q hp))
    ((measurable_components hq).const_smul r) (B := |r| * B)
    ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun p hp => by
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hB p hp) (norm_nonneg r)))
  refine ⟨_, _, fun v => Complex.norm_exp_ofReal_mul_I _, h1, fun g hg hg1 => ?_⟩
  have hg0 (p : ℝ × EuclideanSpace ℝ (Fin 3)) : g (q p) ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [hg1])
  obtain ⟨F, hF, hFg', -⟩ := Complex.exists_contDiff_log_of_normedSpace (hg.comp hq).contDiff hg0
    (Complex.exp_log (hg0 0))
  have hFg (p : ℝ × EuclideanSpace ℝ (Fin 3)) : Complex.exp (F p) = g (q p) := hFg' p
  have hφ : ContDiff ℝ ∞ fun p => (F p).im := Complex.imCLM.contDiff.comp hF
  have h2 (p : ℝ × EuclideanSpace ℝ (Fin 3)) : Complex.exp ((F p).im * Complex.I) = g (q p) := by
    have h3 : Real.exp (F p).re = 1 := by
      rw [← Complex.norm_exp, hFg]
      exact hg1 _
    rw [← hFg]
    conv_rhs => rw [← Complex.re_add_im (F p), Real.exp_eq_one_iff _ |>.1 h3]
    simp
  refine ⟨fun p => (F p).im, hφ.continuous, h2, ?_⟩
  refine congrArg (fun s : ℝ => Complex.exp (s * Complex.I)) ?_
  have hd (p : ℝ × EuclideanSpace ℝ (Fin 3)) : HasDerivAt (fun t => (F (t, p.2)).im)
      (fderiv ℝ (fun p => (F p).im) p (1, 0)) p.1 :=
    ((hφ.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h3 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (fun p => (F p).im) p (1, 0) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h4 (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ⟪(r • components T q) p, gaugeForm T g (q p)⟫ =
      r * fderiv ℝ (fun p => (F p).im) p (1, 0) :=
    (real_inner_smul_left _ _ _).trans (congrArg (r * ·) ((inner_components_gaugeForm hq
      (hg.mdifferentiable (by simp)) (hφ.differentiable (by simp)) h2 p).trans (hd p).deriv))
  simp only [h4]
  rw [integral_const_mul, ← mul_neg]
  congr 1
  have h5 : ∫ p in K, fderiv ℝ (fun p => (F p).im) p (1, 0) =
      ∫ y in D, ∫ t in Icc a b, fderiv ℝ (fun p => (F p).im) (t, y) (1, 0) := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod]
    · rfl
    · exact ((h3.comp continuous_swap).continuousOn.integrableOn_compact (hD.prod isCompact_Icc))
  rw [h5, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h6 : ∫ t in a..b, fderiv ℝ (fun p => (F p).im) (t, y) (1, 0) =
      (F (b, y)).im - (F (a, y)).im :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (F (t, y)).im)
      (fun t _ => hd (t, y))
      (Continuous.intervalIntegrable (h3.comp (continuous_id.prodMk continuous_const)) _ _)
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, h6, neg_sub]

end FurtherProofs.MonopoleKnot
