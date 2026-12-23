/-
Pairs near an irreducible pair which lie in one orbit of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Unique

/-!
# Pairs in one orbit near an irreducible pair

Let a gauge transformation `g` carry the pair `u + v` to `u + w`, where `v` and `w` are small in
`L²_1`.  If both are in the slice through `u`, then `g` is one.  In general the difference of `v`
and `w` is a tangent vector of the orbit of `u` up to terms of second order.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_eq_one`: uniqueness in the slice.
* `FurtherProofs.MonopoleKnot.exists_abs_apply_le`: the difference of two pairs in one orbit.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal
open Set Manifold MeasureTheory Module WithLp
open FurtherProofs.PropertyP (IsExhaustion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {u v w : M → PairSpace} {g : M → ℂ}

namespace IsGaugeBetween

variable (hg : IsGaugeBetween T u v w g) (x : M)
include hg

/-- The derivative of the imaginary part. -/
theorem gradient_im : (MetricBundle.trivial T ℝ).gradient (fun y => (g y).im) x =
    (g x).re • gaugeForm T g x := by
  have hd := hg.contMDiff.mdifferentiableAt (x := x) (by simp)
  ext i
  rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
  refine (frameDeriv_clm_apply T.frame i Complex.imCLM hd).trans ?_
  rw [frameDeriv_eq_gaugeForm_smul hd (.of_forall hg.norm_eq_one)]
  simp [mul_comm]

/-- The derivative of the real part. -/
theorem gradient_re : (MetricBundle.trivial T ℝ).gradient (fun y => (g y).re - 1) x =
    -((g x).im • gaugeForm T g x) := by
  have hd := hg.contMDiff.mdifferentiableAt (x := x) (by simp)
  ext i
  have h1 : (fun y => (g y).re - 1) = fun y => Complex.reCLM (g y) + -1 :=
    funext fun y => sub_eq_add_neg _ _
  rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial, h1, frameDeriv_fun_add T.frame i
    (f := fun y => Complex.reCLM (g y)) (Complex.reCLM.differentiableAt.mdifferentiableAt.comp x hd)
    mdifferentiableAt_const, frameDeriv_fun_const, add_zero, frameDeriv_clm_apply T.frame i _ hd,
    frameDeriv_eq_gaugeForm_smul hd (.of_forall hg.norm_eq_one)]
  simp [mul_comm]

/-- The form of the transformation is the difference of the forms. -/
theorem gaugeForm_eq : gaugeForm T g x = (v x).fst - (w x).fst := by
  rw [hg.fst_eq, sub_sub_cancel]

theorem norm_gaugeForm_le : ‖gaugeForm T g x‖ ≤ ‖v x‖ + ‖w x‖ := by
  rw [hg.gaugeForm_eq]
  exact (norm_sub_le _ _).trans (add_le_add (WithLp.norm_fst_le _ _) (WithLp.norm_fst_le _ _))

/-- The product of the direction of the orbit with the difference of the spinors. -/
theorem inner_phase_sub : ⟪phase Complex.I (u x).snd, (v x).snd⟫ -
    ⟪phase Complex.I (u x).snd, (w x).snd⟫ =
      -(((g x).re - 1) * ⟪phase Complex.I (u x).snd, (v x).snd⟫ +
        (‖(u x).snd‖ ^ 2 + ⟪(u x).snd, (v x).snd⟫) * (g x).im) := by
  have h1 (p : ℍ[ℝ]) : ⟪phase Complex.I p, p⟫ = 0 := by
    rw [phase_apply, Quaternion.inner_def]
    simp
    ring
  have h2 (p q : ℍ[ℝ]) : ⟪phase Complex.I p, phase Complex.I q⟫ = ⟪p, q⟫ := by
    rw [phase_apply, phase_apply, Quaternion.inner_def, Quaternion.inner_def]
    simp
    ring
  rw [hg.snd_eq, phase_eq (g x - 1), phase_eq (g x)]
  simp only [inner_add_right, real_inner_smul_right, h1, h2, real_inner_self_eq_norm_sq]
  simp
  ring

theorem norm_mul_norm_le : ‖(u x).snd‖ * ‖g x - 1‖ ≤ ‖v x‖ + ‖w x‖ := by
  rw [← norm_phase, eq_sub_of_add_eq (hg.snd_eq x).symm, add_comm]
  refine (norm_sub_le _ _).trans (add_le_add (WithLp.norm_snd_le _ _) ?_)
  rw [norm_phase, hg.norm_eq_one, mul_one]
  exact WithLp.norm_snd_le _ _

/-- The difference of the pairs is a vector of the orbit of the centre, up to second order. -/
theorem norm_sub_sub_le : ‖v x - w x - toLp 2 ((g x).re • gaugeForm T g x,
    -((g x).im • phase Complex.I (u x).snd))‖ ≤ 3 * (‖g x - 1‖ * (‖v x‖ + ‖w x‖)) := by
  set r : PairSpace := v x - w x - toLp 2 ((g x).re • gaugeForm T g x,
    -((g x).im • phase Complex.I (u x).snd)) with hr
  have h1 : r.fst = -(((g x).re - 1) • gaugeForm T g x) := by
    have h : r.fst = (v x).fst - (w x).fst - (g x).re • gaugeForm T g x := rfl
    rw [h, ← hg.gaugeForm_eq]
    module
  have h2 : r.snd = -(((g x).re - 1) • (u x).snd) - phase (g x - 1) (v x).snd := by
    have h : r.snd = (v x).snd - (w x).snd - -((g x).im • phase Complex.I (u x).snd) := rfl
    rw [h, hg.snd_eq, phase_eq (g x - 1) (u x).snd, map_sub phase, LinearMap.sub_apply, phase_one]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    abel
  have h3 : ‖g x - 1‖ ^ 2 = -2 * ((g x).re - 1) := by
    have h := hg.norm_eq_one x
    have h' : ‖g x‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h' ⊢
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linear_combination h'
  have h4 : |(g x).re - 1| ≤ ‖g x - 1‖ := by
    simpa using Complex.abs_re_le_norm (g x - 1)
  have h5 : |(g x).re - 1| ≤ ‖g x - 1‖ * ‖g x - 1‖ := by
    rw [← sq, h3, abs_of_nonpos (by nlinarith [sq_nonneg ‖g x - 1‖])]
    nlinarith [sq_nonneg ‖g x - 1‖]
  have hd := norm_nonneg (g x - 1)
  have b1 : ‖((g x).re - 1) • gaugeForm T g x‖ ≤ ‖g x - 1‖ * (‖v x‖ + ‖w x‖) := by
    rw [norm_smul]
    exact mul_le_mul h4 (hg.norm_gaugeForm_le x) (norm_nonneg _) hd
  have b2 : ‖((g x).re - 1) • (u x).snd‖ ≤ ‖g x - 1‖ * (‖v x‖ + ‖w x‖) := by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (hg.norm_mul_norm_le x) hd]
  have b3 : ‖phase (g x - 1) (v x).snd‖ ≤ ‖g x - 1‖ * (‖v x‖ + ‖w x‖) := by
    rw [norm_phase, mul_comm]
    exact mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le _ _).trans
      (le_add_of_nonneg_right (norm_nonneg _))) hd
  have h6 := norm_le_norm_fst_add_norm_snd r
  rw [h1, h2, norm_neg] at h6
  have h7 := norm_sub_le (-(((g x).re - 1) • (u x).snd)) (phase (g x - 1) (v x).snd)
  rw [norm_neg] at h7
  linarith

end IsGaugeBetween

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {C : ℝ≥0} {φ : M → ℍ[ℝ]}

namespace HasPhaseGap

/-- A spinor with a gap is bounded. -/
theorem norm_le (hC : HasPhaseGap T φ C) (x : M) : ‖φ x‖ ≤ 1 + C := by
  have h1 : ‖φ x‖ ^ 2 ≤ C := hC.le x
  nlinarith [norm_nonneg (φ x), C.2, sq_nonneg (‖φ x‖ - 1)]

/-- A function whose derivative and whose product with the spinor are small is small. -/
theorem exists_isJet [T2Space M] {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) (hC : HasPhaseGap T φ C)
    {f a : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf2 : MemLp f 2 T.volume) (ha : MemLp a 2 T.volume)
    (h1 : ∀ x, ‖(MetricBundle.trivial T ℝ).gradient f x‖ ≤ a x) (h2 : ∀ x, ‖φ x‖ * |f x| ≤ a x) :
    ∃ J : (MetricBundle.trivial T ℝ).jets, (MetricBundle.trivial T ℝ).IsJet J.1 f ∧
      ‖J‖ ≤ (2 * C + 1) * ‖ha.toLp a‖ := by
  have hs : (MetricBundle.trivial T ℝ).IsSmooth f := MetricBundle.isSmooth_trivial.2 hf
  obtain ⟨J, hJ⟩ := MetricBundle.exists_isJet_of_memLp hτ hs hf2
    (ha.of_le hs.stronglyMeasurable_gradient.aestronglyMeasurable
      (ae_of_all _ fun x => (h1 x).trans (le_abs_self _)))
  refine ⟨J, hJ, ?_⟩
  have h3 : ‖(MetricBundle.trivial T ℝ).jetGradient J‖ ≤ ‖ha.toLp a‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hJ.snd_ae_eq, ha.coeFn_toLp] with x h3 h4
    rw [h4]
    exact (congrArg norm h3).trans_le ((h1 x).trans (le_abs_self _))
  have h4 : ∫ x, ‖φ x‖ ^ 2 * (MetricBundle.trivial T ℝ).jetValue J x ^ 2 ∂T.volume ≤
      ‖ha.toLp a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      (L2.integrable_inner (𝕜 := ℝ) _ _) ?_
    filter_upwards [hJ.fst_ae_eq, ha.coeFn_toLp] with x h3 h4
    rw [h4, real_inner_self_eq_norm_sq, ← mul_pow, ← sq_abs, abs_mul, abs_norm]
    have h5 : (MetricBundle.trivial T ℝ).jetValue J x = f x := h3
    rw [h5]
    exact pow_le_pow_left₀ (by positivity) ((h2 x).trans (le_abs_self _)) 2
  have h5 : ‖J‖ ^ 2 ≤ _ := hC.sq_norm_le J
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine h5.trans ?_
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h7 : (0 : ℝ) ≤ C := C.2
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h6 h4) h7, sq_nonneg ‖ha.toLp a‖,
    mul_nonneg h7 (sq_nonneg ‖ha.toLp a‖), mul_nonneg (sq_nonneg (C : ℝ)) (sq_nonneg ‖ha.toLp a‖)]

end HasPhaseGap

omit [TopologicalSpace M] [BorelSpace M] in
private theorem eLpNorm_norm_add_norm_le {V : Type*} [NormedAddCommGroup V] {μ : Measure M}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f k : M → V} (hf : AEStronglyMeasurable f μ)
    (hk : AEStronglyMeasurable k μ) :
    eLpNorm (fun x => ‖f x‖ + ‖k x‖) p μ ≤ eLpNorm f p μ + eLpNorm k p μ := by
  refine (eLpNorm_add_le hf.norm hk.norm hp).trans_eq ?_
  rw [eLpNorm_norm, eLpNorm_norm]

omit [TopologicalSpace M] [BorelSpace M] in
private theorem integrable_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure M} {f k : M → V} (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    Integrable (fun x => ⟪f x, k x⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hk.toLp k)).congr ?_
  filter_upwards [hf.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
  rw [h1, h2]

section Jet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {J : F.jets} {f : M → V}

private theorem memLp_of_isJet (hJ : F.IsJet J.1 f) : MemLp f 2 T.volume :=
  (Lp.memLp J.1.fst).ae_eq hJ.fst_ae_eq

private theorem eLpNorm_two_le (hJ : F.IsJet J.1 f) : eLpNorm f 2 T.volume ≤ ‖J‖ₑ := by
  rw [eLpNorm_congr_ae hJ.fst_ae_eq.symm, ← Lp.enorm_def]
  exact WithLp.enorm_fst_le _ _

private theorem eLpNorm_four_le (h : F.IsEmbedded C) (hJ : F.IsJet J.1 f) :
    eLpNorm f 4 T.volume ≤ C * ‖J‖ₑ :=
  (eLpNorm_congr_ae hJ.fst_ae_eq.symm).trans_le (h J)

end Jet

/-- **Green's identity** for a smooth form and a section of class `L²_1`. -/
private theorem integral_inner_jetGradient [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {a : M → PiLp 2 fun _ : Fin 4 => V}
    (ha : F.forms.IsSmooth a) (ha2 : MemLp a 2 T.volume) (hd : MemLp (F.divergence a) 2 T.volume)
    (K : F.jets) : ∫ x, ⟪a x, F.jetGradient K x⟫ ∂T.volume =
      -∫ x, ⟪F.divergence a x, F.jetValue K x⟫ ∂T.volume := by
  have h : ⟪ha2.toLp a, F.jetGradient K⟫ = -⟪hd.toLp _, F.jetValue K⟫ := by
    refine MetricBundle.jets_induction (isClosed_eq
      (continuous_const.inner F.jetGradient.continuous)
      (continuous_const.inner F.jetValue.continuous).neg) (fun K f hf hK => ?_) K
    have h1 := F.integral_inner_divergence hK.isSmooth ha (.inl hf)
    rw [L2.inner_def, Pi.neg_apply, L2.inner_def]
    refine (integral_congr_ae ?_).trans ((neg_eq_iff_eq_neg.1 h1.symm).trans
      (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [ha2.coeFn_toLp, hK.snd_ae_eq] with x h2 h3
      rw [h2, real_inner_comm]
      exact congrArg (⟪·, a x⟫) h3
    · filter_upwards [hd.coeFn_toLp, hK.fst_ae_eq] with x h2 h3
      rw [h2, real_inner_comm]
      exact congrArg (⟪F.divergence a x, ·⟫) h3.symm
  rw [L2.inner_def, L2.inner_def] at h
  refine (integral_congr_ae ?_).trans (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [ha2.coeFn_toLp] with x h2
    rw [h2]
  · filter_upwards [hd.coeFn_toLp] with x h2
    rw [h2]

variable {S : SpincBundle T}

private theorem memLp_inner_phase (hC : HasPhaseGap T (fun x => (u x).snd) C)
    (hu : S.pairs.IsSmooth u) {k : M → PairSpace} (hk : MemLp k 2 T.volume) :
    MemLp (fun x => ⟪phase Complex.I (u x).snd, (k x).snd⟫) 2 T.volume := by
  have h1 : StronglyMeasurable fun x => phase Complex.I (u x).snd :=
    (phase Complex.I).continuous_of_finiteDimensional.comp_stronglyMeasurable
      (MetricBundle.isSmooth_prod.1 hu).2.stronglyMeasurable
  have h2 : MemLp (fun x => (k x).snd) 2 T.volume :=
    (WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).comp_memLp' hk
  refine (h2.norm.const_mul (1 + C : ℝ)).mono' (h1.aestronglyMeasurable.inner h2.1)
    (ae_of_all _ fun x => ?_)
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_phase, Complex.norm_I, mul_one]
  exact hC.norm_le x

/-- **Green's identity** for a pair which is orthogonal to the orbit of the centre. -/
private theorem integral_inner_of_fixing [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] (hC : HasPhaseGap T (fun x => (u x).snd) C) (hu : S.pairs.IsSmooth u)
    {k : M → PairSpace} (hk : S.pairs.IsSmooth k) (hk2 : MemLp k 2 T.volume)
    (hk0 : SpincBundle.fixing T u k = 0) (K : (MetricBundle.trivial T ℝ).jets) :
    ∫ x, ⟪(k x).fst, (MetricBundle.trivial T ℝ).jetGradient K x⟫ ∂T.volume =
      ∫ x, ⟪phase Complex.I (u x).snd, (k x).snd⟫ * (MetricBundle.trivial T ℝ).jetValue K x
        ∂T.volume := by
  have h1 : (MetricBundle.trivial T ℝ).divergence (fun y => (k y).fst) =
      fun x => -⟪phase Complex.I (u x).snd, (k x).snd⟫ := funext fun x =>
    eq_neg_of_add_eq_zero_left (congrArg (fun p : PairSpace => p.fst 0) (congrFun hk0 x))
  have h2 := integral_inner_jetGradient (MetricBundle.isSmooth_prod.1 hk).1
    ((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).comp_memLp' hk2)
    (h1 ▸ (memLp_inner_phase hC hu hk2).neg) K
  have h3 (a b : ℝ) : -⟪-a, b⟫ = a * b := by
    rw [inner_neg_left, neg_neg, real_inner_comm]
    rfl
  rw [h2, ← integral_neg, h1]
  exact integral_congr_ae (ae_of_all _ fun x => h3 _ _)

/-- The distance of a gauge transformation from one in `L⁴`. -/
private theorem eLpNorm_norm_sub_one_le (hC : HasPhaseGap T φ C)
    {K K' : (MetricBundle.trivial T ℝ).jets} {N : ℝ}
    (hK : (MetricBundle.trivial T ℝ).IsJet K.1 fun x => (g x).im)
    (hK' : (MetricBundle.trivial T ℝ).IsJet K'.1 fun x => (g x).re - 1) (hN : ‖K‖ ≤ N)
    (hN' : ‖K'‖ ≤ N) :
    eLpNorm (fun x => ‖g x - 1‖) 4 T.volume ≤ ENNReal.ofReal (2 * C * N) := by
  have hC0 : (0 : ℝ) ≤ C := C.2
  refine le_trans (eLpNorm_mono_ae_real (g := fun x => ‖(MetricBundle.trivial T ℝ).jetValue K' x‖ +
    ‖(MetricBundle.trivial T ℝ).jetValue K x‖) ?_)
    ((eLpNorm_norm_add_norm_le (by norm_num) (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _)).trans ((add_le_add (hC.eLpNorm_le K') (hC.eLpNorm_le K)).trans
        ?_))
  · filter_upwards [hK.fst_ae_eq, hK'.fst_ae_eq] with x h4 h5
    have h6 : (MetricBundle.trivial T ℝ).jetValue K x = (g x).im := h4
    have h7 : (MetricBundle.trivial T ℝ).jetValue K' x = (g x).re - 1 := h5
    rw [norm_norm, h6, h7]
    simpa using Complex.norm_le_abs_re_add_abs_im (g x - 1)
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hC0,
      ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hN hN') hC0]

/-- The tangent vectors of the orbit of the centre, for functions of class `L²_1`. -/
private theorem exists_orbitMap (hu : S.pairs.IsSmooth u)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) :
    ∃ B : (MetricBundle.trivial T ℝ).jets →L[ℝ] Lp PairSpace 2 T.volume, ∀ K, B K =ᵐ[T.volume]
      fun x => toLp 2 ((MetricBundle.trivial T ℝ).jetGradient K x,
        -((MetricBundle.trivial T ℝ).jetValue K x • phase Complex.I (u x).snd)) := by
  have h1 : StronglyMeasurable fun x => (toLp 2 (0, phase Complex.I (u x).snd) : PairSpace) :=
    (prod_continuous_toLp 2 _ _).comp_stronglyMeasurable (stronglyMeasurable_const.prodMk
      ((phase Complex.I).continuous_of_finiteDimensional.comp_stronglyMeasurable
        (MetricBundle.isSmooth_prod.1 hu).2.stronglyMeasurable))
  have h2 : MemLp (fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight
      (toLp 2 (0, phase Complex.I (u x).snd) : PairSpace)) ∞ T.volume := by
    refine memLp_top_of_bound (E := ℝ →L[ℝ] PairSpace) ?_ (1 + C) (ae_of_all _ fun x => ?_)
    · exact ((ContinuousLinearMap.smulRightL ℝ ℝ PairSpace
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_stronglyMeasurable h1).aestronglyMeasurable
    · rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul,
        norm_toLp_snd, norm_phase, Complex.norm_I, mul_one]
      exact hC.norm_le x
  obtain ⟨ι, hι⟩ : ∃ ι : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] PairSpace, ∀ a, ι a = toLp 2 (a, 0) :=
    ⟨(prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L .inl ℝ _ _, fun _ => rfl⟩
  refine ⟨ι.compLpL 2 T.volume ∘L (MetricBundle.trivial T ℝ).jetGradient -
    fieldMulL T.volume _ h2 ∘L (MetricBundle.trivial T ℝ).jetValue, fun K => ?_⟩
  filter_upwards [ι.coeFn_compLpL ((MetricBundle.trivial T ℝ).jetGradient K),
    coeFn_fieldMulL h2 ((MetricBundle.trivial T ℝ).jetValue K),
    Lp.coeFn_sub (ι.compLpL 2 T.volume ((MetricBundle.trivial T ℝ).jetGradient K))
      (fieldMulL T.volume _ h2 ((MetricBundle.trivial T ℝ).jetValue K))] with x h3 h4 h5
  refine h5.trans ((congrArg₂ (· - ·) (h3.trans (hι _)) h4).trans ?_)
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact (congrArg _ (smul_zero _)).trans (sub_zero _)
  · exact zero_sub _

/-- The difference of two pairs in one orbit and of a tangent vector of the orbit. -/
private theorem ae_norm_sub_le (hg : IsGaugeBetween T u v w g) {a b c : Lp PairSpace 2 T.volume}
    (ha : a =ᵐ[T.volume] v) (hb : b =ᵐ[T.volume] w)
    (hc : c =ᵐ[T.volume] fun x => toLp 2 ((g x).re • gaugeForm T g x,
      -((g x).im • phase Complex.I (u x).snd))) :
    ∀ᵐ x ∂T.volume, ‖(a - b - c) x‖ ≤ 3 * (‖g x - 1‖ * (‖v x‖ + ‖w x‖)) := by
  filter_upwards [Lp.coeFn_sub (a - b) c, Lp.coeFn_sub a b, ha, hb, hc] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5]
  exact hg.norm_sub_sub_le x

variable [T2Space M] {τ : M → ℝ}

/-- The parts of a gauge transformation between two small pairs are small. -/
private theorem exists_isJet_parts (hτ : IsExhaustion T.frame τ)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) {J J' : S.pairs.jets} (hJ : S.pairs.IsJet J.1 v)
    (hJ' : S.pairs.IsJet J'.1 w) (hg : IsGaugeBetween T u v w g)
    (hg2 : MemLp (fun x => g x - 1) 2 T.volume) : ∃ K L : (MetricBundle.trivial T ℝ).jets,
      (MetricBundle.trivial T ℝ).IsJet K.1 (fun x => (g x).im) ∧
      (MetricBundle.trivial T ℝ).IsJet L.1 (fun x => (g x).re - 1) ∧
        ‖K‖ ≤ (2 * C + 1) * (‖J‖ + ‖J'‖) ∧ ‖L‖ ≤ (2 * C + 1) * (‖J‖ + ‖J'‖) := by
  have hv := memLp_of_isJet hJ
  have hw := memLp_of_isJet hJ'
  have ha : MemLp (fun x => ‖v x‖ + ‖w x‖) 2 T.volume := hv.norm.add hw.norm
  have ha' : ‖ha.toLp _‖ ≤ ‖J‖ + ‖J'‖ := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((eLpNorm_norm_add_norm_le (by norm_num) hv.1 hw.1).trans ?_)
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
    exact add_le_add (eLpNorm_two_le hJ) (eLpNorm_two_le hJ')
  have hre : ContMDiff I 𝓘(ℝ) ∞ fun x => (g x).re - 1 :=
    (Complex.reCLM.contDiff.contMDiff.comp hg.contMDiff).sub contMDiff_const
  have him : ContMDiff I 𝓘(ℝ) ∞ fun x => (g x).im :=
    Complex.imCLM.contDiff.contMDiff.comp hg.contMDiff
  have h1 (x : M) : |(g x).re| ≤ 1 ∧ |(g x).im| ≤ 1 :=
    ⟨(Complex.abs_re_le_norm _).trans_eq (hg.norm_eq_one x),
      (Complex.abs_im_le_norm _).trans_eq (hg.norm_eq_one x)⟩
  have h2 (x : M) : |(g x).re - 1| ≤ ‖g x - 1‖ ∧ |(g x).im| ≤ ‖g x - 1‖ := by
    have h3 := Complex.abs_re_le_norm (g x - 1)
    have h4 := Complex.abs_im_le_norm (g x - 1)
    rw [Complex.sub_re, Complex.one_re] at h3
    rw [Complex.sub_im, Complex.one_im, sub_zero] at h4
    exact ⟨h3, h4⟩
  have h3 (x : M) : ‖(MetricBundle.trivial T ℝ).gradient (fun x => (g x).im) x‖ ≤
      ‖v x‖ + ‖w x‖ := by
    rw [hg.gradient_im, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1 x).1).trans (hg.norm_gaugeForm_le x)
  have h4 (x : M) : ‖(MetricBundle.trivial T ℝ).gradient (fun x => (g x).re - 1) x‖ ≤
      ‖v x‖ + ‖w x‖ := by
    rw [hg.gradient_re, norm_neg, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1 x).2).trans (hg.norm_gaugeForm_le x)
  obtain ⟨K, hK, hK'⟩ := hC.exists_isJet hτ him (hg2.mono him.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (h2 x).2)) ha h3 fun x =>
      (mul_le_mul_of_nonneg_left (h2 x).2 (norm_nonneg _)).trans (hg.norm_mul_norm_le x)
  obtain ⟨L, hL, hL'⟩ := hC.exists_isJet hτ hre (hg2.mono hre.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (h2 x).1)) ha h4 fun x =>
      (mul_le_mul_of_nonneg_left (h2 x).1 (norm_nonneg _)).trans (hg.norm_mul_norm_le x)
  have h5 : (0 : ℝ) ≤ 2 * C + 1 := by positivity
  exact ⟨K, L, hK, hL, hK'.trans (mul_le_mul_of_nonneg_left ha' h5),
    hL'.trans (mul_le_mul_of_nonneg_left ha' h5)⟩

/-- The product of the sizes of a gauge transformation and of the pairs. -/
private theorem eLpNorm_mul_le (hτ : IsExhaustion T.frame τ)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hC' : S.pairs.IsEmbedded C) {J J' : S.pairs.jets}
    (hJ : S.pairs.IsJet J.1 v) (hJ' : S.pairs.IsJet J'.1 w) (hg : IsGaugeBetween T u v w g)
    (hg2 : MemLp (fun x => g x - 1) 2 T.volume) :
    eLpNorm (fun x => ‖g x - 1‖ * (‖v x‖ + ‖w x‖)) 2 T.volume ≤
      ENNReal.ofReal (2 * C * (2 * C + 1) * C * (‖J‖ + ‖J'‖) ^ 2) := by
  obtain ⟨K, K', hK, hK', hKJ, hKJ'⟩ := exists_isJet_parts hτ hC hJ hJ' hg hg2
  have := SeibergWitten.holderTriple_four
  have hC0 : (0 : ℝ) ≤ C := C.2
  have hv := (memLp_of_isJet hJ).1
  have hw := (memLp_of_isJet hJ').1
  have h4 : eLpNorm (fun x => ‖g x - 1‖) 4 T.volume ≤
      ENNReal.ofReal (2 * C * (2 * C + 1) * (‖J‖ + ‖J'‖)) := by
    rw [mul_assoc]
    exact eLpNorm_norm_sub_one_le hC hK hK' hKJ hKJ'
  have h5 : eLpNorm (fun x => ‖v x‖ + ‖w x‖) 4 T.volume ≤ ENNReal.ofReal (C * (‖J‖ + ‖J'‖)) := by
    refine ((eLpNorm_norm_add_norm_le (by norm_num) hv hw).trans
      (add_le_add (eLpNorm_four_le hC' hJ) (eLpNorm_four_le hC' hJ'))).trans_eq ?_
    rw [← mul_add, ENNReal.ofReal_mul hC0, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ofReal_norm, ofReal_norm, ENNReal.ofReal_coe_nnreal]
  refine (eLpNorm_smul_le_mul_eLpNorm (hv.norm.add hw.norm) hg2.norm.1).trans
    ((mul_le_mul' h4 h5).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Pairs in one orbit differ by a tangent vector of the orbit, up to second order**: functionals
which vanish on these vectors are small on the difference. -/
theorem exists_abs_apply_le (hτ : IsExhaustion T.frame τ) (hu : S.pairs.IsSmooth u)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hC' : S.pairs.IsEmbedded C)
    {A : Lp PairSpace 2 T.volume →L[ℝ] ℝ}
    (hA : ∀ (f : M → ℝ) (h : Lp PairSpace 2 T.volume), ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
      (h =ᵐ[T.volume] fun x => toLp 2 ((MetricBundle.trivial T ℝ).gradient f x,
        -(f x • phase Complex.I (u x).snd))) → A h = 0) : ∃ K : ℝ,
      ∀ v w (J J' : S.pairs.jets), S.pairs.IsJet J.1 v → S.pairs.IsJet J'.1 w →
        ∀ g, IsGaugeBetween T u v w g → MemLp (fun x => g x - 1) 2 T.volume →
          |A (S.pairs.jetValue J - S.pairs.jetValue J')| ≤ K * (‖J‖ + ‖J'‖) ^ 2 := by
  obtain ⟨B, hB⟩ := exists_orbitMap hu hC
  have hAB (K : (MetricBundle.trivial T ℝ).jets) : A (B K) = 0 := by
    refine MetricBundle.jets_induction (P := fun K => A (B K) = 0)
      (isClosed_eq (A.continuous.comp B.continuous) continuous_const) (fun K f hf hK => ?_) K
    refine hA f _ (MetricBundle.isSmooth_trivial.1 hK.isSmooth) hf ?_
    filter_upwards [hB K, hK.fst_ae_eq, hK.snd_ae_eq] with x h1 h2 h3
    have h4 : (MetricBundle.trivial T ℝ).jetValue K x = f x := h2
    have h5 : (MetricBundle.trivial T ℝ).jetGradient K x =
      (MetricBundle.trivial T ℝ).gradient f x := h3
    rw [h1, h4, h5]
  refine ⟨‖A‖ * (3 * (2 * C * (2 * C + 1) * C)), fun v w J J' hJ hJ' g hg hg2 => ?_⟩
  obtain ⟨K, -, hK, -⟩ := exists_isJet_parts hτ hC hJ hJ' hg hg2
  have h6 := eLpNorm_mul_le hτ hC hC' hJ hJ' hg hg2
  have hb : MemLp (fun x => ‖g x - 1‖ * (‖v x‖ + ‖w x‖)) 2 T.volume :=
    ⟨hg2.norm.1.mul ((memLp_of_isJet hJ).1.norm.add (memLp_of_isJet hJ').1.norm),
      h6.trans_lt ENNReal.ofReal_lt_top⟩
  have h7 : ‖S.pairs.jetValue J - S.pairs.jetValue J' - B K‖ ≤
      3 * (2 * C * (2 * C + 1) * C * (‖J‖ + ‖J'‖) ^ 2) := by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := hb.toLp _) (c := 3) ?_).trans
      (mul_le_mul_of_nonneg_left ((Lp.norm_toLp _ hb).trans_le
        (ENNReal.toReal_le_of_le_ofReal (by positivity) h6)) (by norm_num))
    have h8 : B K =ᵐ[T.volume] fun x => toLp 2 ((g x).re • gaugeForm T g x,
        -((g x).im • phase Complex.I (u x).snd)) := by
      filter_upwards [hB K, hK.fst_ae_eq, hK.snd_ae_eq] with x h1 h2 h3
      have h4 : (MetricBundle.trivial T ℝ).jetValue K x = (g x).im := h2
      have h5 : (MetricBundle.trivial T ℝ).jetGradient K x = (g x).re • gaugeForm T g x :=
        h3.trans (hg.gradient_im x)
      rw [h1, h4, h5]
    filter_upwards [ae_norm_sub_le hg (a := S.pairs.jetValue J) (b := S.pairs.jetValue J')
      hJ.fst_ae_eq hJ'.fst_ae_eq h8, hb.coeFn_toLp] with x h1 h2
    rwa [h2, Real.norm_of_nonneg (r := ‖g x - 1‖ * (‖v x‖ + ‖w x‖)) (by positivity)]
  have h8 : A (S.pairs.jetValue J - S.pairs.jetValue J') =
      A (S.pairs.jetValue J - S.pairs.jetValue J' - B K) := by
    rw [map_sub A _ (B K), hAB, sub_zero]
  rw [h8, mul_assoc, mul_assoc 3]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left h7 (norm_nonneg A))

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The equation for the form of a gauge transformation between two pairs in the slice. -/
private theorem integral_inner_gaugeForm (hu : S.pairs.IsSmooth u)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) {J J' : S.pairs.jets} (hJ : S.pairs.IsJet J.1 v)
    (hJ' : S.pairs.IsJet J'.1 w) (hv0 : SpincBundle.fixing T u v = 0)
    (hw0 : SpincBundle.fixing T u w = 0) (hg : IsGaugeBetween T u v w g)
    (K : (MetricBundle.trivial T ℝ).jets) :
    ∫ x, ⟪gaugeForm T g x, (MetricBundle.trivial T ℝ).jetGradient K x⟫ ∂T.volume =
      -∫ x, (((g x).re - 1) * ⟪phase Complex.I (u x).snd, (v x).snd⟫ +
        (‖(u x).snd‖ ^ 2 + ⟪(u x).snd, (v x).snd⟫) * (g x).im) *
          (MetricBundle.trivial T ℝ).jetValue K x ∂T.volume := by
  have hv := memLp_of_isJet hJ
  have hw := memLp_of_isJet hJ'
  have h1 := integral_inner_of_fixing hC hu hJ.isSmooth hv hv0 K
  have h2 := integral_inner_of_fixing hC hu hJ'.isSmooth hw hw0 K
  have i1 {k : M → PairSpace} (hk : MemLp k 2 T.volume) : Integrable (fun x =>
      ⟪(k x).fst, (MetricBundle.trivial T ℝ).jetGradient K x⟫) T.volume :=
    integrable_inner ((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).comp_memLp' hk)
      (Lp.memLp _)
  have i2 {k : M → PairSpace} (hk : MemLp k 2 T.volume) : Integrable (fun x =>
      ⟪phase Complex.I (u x).snd, (k x).snd⟫ * (MetricBundle.trivial T ℝ).jetValue K x)
        T.volume := (memLp_inner_phase hC hu hk).integrable_mul (Lp.memLp _)
  have h3 := (integral_sub (i1 hv) (i1 hw)).trans
    ((congrArg₂ (· - ·) h1 h2).trans (integral_sub (i2 hv) (i2 hw)).symm)
  rw [← integral_neg]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h3.trans
    (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · exact (congrArg (⟪·, _⟫) (hg.gaugeForm_eq x)).trans (inner_sub_left _ _ _)
  · refine (sub_mul _ _ _).symm.trans ?_
    rw [hg.inner_phase_sub]
    exact neg_mul _ _

variable (I M C) in
/-- **Uniqueness in the slice**: a gauge transformation between two small pairs in the slice through
an irreducible pair is one.  How small the pairs have to be depends on the constant of the gap and
of the embedding alone. -/
theorem exists_forall_eq_one : ∃ δ : ℝ, 0 < δ ∧
    ∀ {T : MetricFrame I M 4} {S : SpincBundle T} {u v w : M → PairSpace} {g : M → ℂ} {τ : M → ℝ}
      {J J' : S.pairs.jets}, IsExhaustion T.frame τ → S.pairs.IsSmooth u →
        HasPhaseGap T (fun x => (u x).snd) C → S.pairs.IsEmbedded C → S.pairs.IsJet J.1 v →
          S.pairs.IsJet J'.1 w → ‖J‖ ≤ δ → ‖J'‖ ≤ δ → SpincBundle.fixing T u v = 0 →
            SpincBundle.fixing T u w = 0 → IsGaugeBetween T u v w g →
              MemLp (fun x => g x - 1) 2 T.volume → g = 1 := by
  set δ : ℝ≥0 := (32 * (1 + C) ^ 5)⁻¹ with hδ
  have hδ1 : δ * (32 * (1 + C) ^ 5) ≤ 1 := (inv_mul_cancel₀ (by positivity)).le
  set ε : ℝ≥0 := δ / (2 * (1 + C)) with hε
  have hε1 : (1 + C) * (ε + ε) = δ := by
    rw [hε]
    field_simp
    ring
  refine ⟨ε, by positivity, fun {T S u v w g τ J J'} hτ hu hC hC' hJ hJ' hJε hJε' hv0 hw0 hg hg2 =>
    ?_⟩
  obtain ⟨K, L, hK, hL, -, -⟩ := exists_isJet_parts hτ hC hJ hJ' hg hg2
  have hv := memLp_of_isJet hJ
  have hw := memLp_of_isJet hJ'
  -- the size of the two pairs
  have hs : (1 + C : ℝ≥0) * (‖J‖ₑ + ‖J'‖ₑ) ≤ δ := by
    rw [← hε1, ENNReal.coe_mul, ENNReal.coe_add ε]
    exact mul_le_mul_right (add_le_add (enorm_le_coe.2 hJε) (enorm_le_coe.2 hJε')) _
  have ha2 : (1 + C : ℝ≥0) * eLpNorm (fun x => ‖v x‖ + ‖w x‖) 2 T.volume ≤ δ :=
    (mul_le_mul_right ((eLpNorm_norm_add_norm_le (by norm_num) hv.1 hw.1).trans
      (add_le_add (eLpNorm_two_le hJ) (eLpNorm_two_le hJ'))) _).trans hs
  have ha4 : eLpNorm (fun x => ‖v x‖ + ‖w x‖) 4 T.volume ≤ δ := by
    refine ((eLpNorm_norm_add_norm_le (by norm_num) hv.1 hw.1).trans
      (add_le_add (eLpNorm_four_le hC' hJ) (eLpNorm_four_le hC' hJ'))).trans (le_trans ?_ hs)
    rw [← mul_add]
    exact mul_le_mul_left (by exact_mod_cast le_add_self) _
  have hγ : MemLp (gaugeForm T g) 2 T.volume :=
    ((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).comp_memLp' (hv.sub hw)).ae_eq
      (ae_of_all _ fun x => (hg.gaugeForm_eq x).symm)
  have hα := memLp_inner_phase hC hu hv
  have hu2 := (MetricBundle.isSmooth_prod.1 hu).2.stronglyMeasurable.aestronglyMeasurable
    (μ := T.volume)
  have hv2 := (MetricBundle.isSmooth_prod.1 hJ.isSmooth).2.stronglyMeasurable.aestronglyMeasurable
    (μ := T.volume)
  -- a function which is bounded by the two pairs is small
  have hle {f : M → ℝ} (h : ∀ x, ‖f x‖ ≤ (1 + C) * (‖v x‖ + ‖w x‖)) : eLpNorm f 2 T.volume ≤ δ := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2).trans ha2
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.norm_of_nonneg (r := ‖v x‖ + ‖w x‖) (by positivity)]
    exact h x
  have hvw (x : M) : ‖v x‖ ≤ ‖v x‖ + ‖w x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hKL : ∀ᵐ x ∂T.volume, (MetricBundle.trivial T ℝ).jetValue K x = (g x).im ∧
      (MetricBundle.trivial T ℝ).jetValue L x = (g x).re - 1 := by
    filter_upwards [hK.fst_ae_eq, hL.fst_ae_eq] with x h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨hK0, hL0⟩ := hC.eq_zero_of_gauge hδ1 (σ := K) (τ := L) (γ := hγ.toLp _)
    (α := fun x => ⟪phase Complex.I (u x).snd, (v x).snd⟫) (ρ := fun x => ⟪(u x).snd, (v x).snd⟫)
    (by
      filter_upwards [hK.snd_ae_eq, hKL, hγ.coeFn_toLp] with x h1 h2 h3
      rw [h3, h2.2, add_sub_cancel]
      exact h1.trans (hg.gradient_im x))
    (by
      filter_upwards [hL.snd_ae_eq, hKL, hγ.coeFn_toLp] with x h1 h2 h3
      rw [h3, h2.1]
      exact h1.trans (hg.gradient_re x))
    (by
      filter_upwards [hKL] with x h1
      rw [h1.1, h1.2, add_sub_cancel, ← one_pow 2, ← hg.norm_eq_one x, Complex.sq_norm,
        Complex.normSq_apply]
      ring)
    (by
      refine (eLpNorm_congr_ae hγ.coeFn_toLp).trans_le ((eLpNorm_mono fun x => ?_).trans ha4)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hg.norm_gaugeForm_le x)
    hα.1
    (hle fun x => (norm_inner_le_norm _ _).trans (mul_le_mul (by
      rw [norm_phase, Complex.norm_I, mul_one]
      exact hC.norm_le x) ((WithLp.norm_snd_le _ _).trans (hvw x)) (norm_nonneg _) (by positivity)))
    (hu2.inner hv2)
    (hle fun x => (norm_inner_le_norm _ _).trans (mul_le_mul (hC.norm_le x)
      ((WithLp.norm_snd_le _ _).trans (hvw x)) (norm_nonneg _) (by positivity)))
    (by
      refine (eLpNorm_congr_ae (g := fun x => ‖(u x).snd‖ ^ 2 * ((g x).re - 1)) ?_).trans_le
        (hle fun x => ?_)
      · filter_upwards [hKL] with x h1
        rw [h1.2]
      · have h1 := Complex.abs_re_le_norm (g x - 1)
        rw [Complex.sub_re, Complex.one_re] at h1
        rw [norm_mul, norm_pow, norm_norm, sq, mul_assoc]
        exact mul_le_mul (hC.norm_le x) ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
          (hg.norm_mul_norm_le x)) (by positivity) (by positivity))
    (by
      rw [L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) ((integral_inner_gaugeForm hu hC hJ hJ' hv0 hw0 hg K
        ).trans (congrArg Neg.neg (integral_congr_ae ?_)))
      · filter_upwards [hγ.coeFn_toLp] with x h3
        rw [h3]
      · filter_upwards [hKL] with x h3
        rw [h3.1, h3.2])
  rw [hK0] at hK
  rw [hL0] at hL
  have h1 := hK.section_eq .zero
  have h2 := hL.section_eq .zero
  funext x
  exact Complex.ext (sub_eq_zero.1 (congrFun h2 x)) (congrFun h1 x)

end FurtherProofs.MonopoleKnot
