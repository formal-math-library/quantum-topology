/-
Gauge fixing near an irreducible pair.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ProdJet
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.CircleProduct
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Orbit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Smooth

/-!
# Gauge fixing near an irreducible pair

Near a pair of a form and a spinor, whose spinor is not zero far out, every pair of class `L²_1` is
carried to the slice by a gauge transformation near one.  All constants depend only on the bound `C`
of the geometry and of the spinor.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isGaugeBetween_parts`: the gauge transformation, its
  derivative and the spinor of the transform.
* `FurtherProofs.MonopoleKnot.exists_isGaugeBetween`: gauge fixing for pairs of class `L²_1`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (IsExhaustion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u v w : M → PairSpace} {g : M → ℂ}

namespace IsGaugeBetween

variable (hg : IsGaugeBetween T u v w g)
include hg

/-- The spinor of the transform. -/
theorem isSmooth_snd (hu : S.pairs.IsSmooth u) (hv : S.pairs.IsSmooth v) :
    S.plus.IsSmooth fun x => (w x).snd := by
  have h1 := MetricBundle.isSmooth_trivial (T := T).2 hg.contMDiff
  have h2 := MetricBundle.isSmooth_trivial (T := T).2 (hg.contMDiff.sub (contMDiff_const (c := 1)))
  simp only [hg.snd_eq]
  exact (S.isParallelPairing_phase.isSmooth h2 (MetricBundle.isSmooth_prod.1 hu).2).add
    (S.isParallelPairing_phase.isSmooth h1 (MetricBundle.isSmooth_prod.1 hv).2)

/-- The divergence of the form of the gauge transformation. -/
theorem divergence_gaugeForm (hv : S.pairs.IsSmooth v) (hw : SpincBundle.fixing T u w = 0) (x : M) :
    (MetricBundle.trivial T ℝ).divergence (gaugeForm T g) x =
      (MetricBundle.trivial T ℝ).divergence (fun y => (v y).fst) x +
        ⟪phase Complex.I (u x).snd, (w x).snd⟫ := by
  have h1 : (MetricBundle.trivial T ℝ).divergence (fun y => (w y).fst) x +
      ⟪phase Complex.I (u x).snd, (w x).snd⟫ = 0 :=
    congrArg (fun p : PairSpace => p.fst 0) (congrFun hw x)
  have h2 : (MetricBundle.trivial T ℝ).divergence (fun y => (w y).fst) x =
      (MetricBundle.trivial T ℝ).divergence (fun y => (v y).fst) x -
        (MetricBundle.trivial T ℝ).divergence (gaugeForm T g) x := by
    simp only [hg.fst_eq, MetricBundle.divergence,
      MetricBundle.deriv_sub ((MetricBundle.isSmooth_prod.1 hv).1.isDiffAt x)
        ((isSmooth_gaugeForm hg.contMDiff hg.norm_eq_one).isDiffAt x), PiLp.sub_apply,
      Finset.sum_sub_distrib]
  linarith

variable [BoundarylessManifold I M]

/-- The form of the gauge transformation is closed. -/
theorem sum_valueSymbol_gaugeForm (x : M) :
    ∑ k, valueSymbol ℝ k ((MetricBundle.trivial T ℝ).forms.deriv k (gaugeForm T g) x) =
      WithLp.toLp 2 (Fin.cons ((MetricBundle.trivial T ℝ).divergence (gaugeForm T g) x) 0) := by
  have h (i j : Fin 4) : (MetricBundle.trivial T ℝ).forms.deriv i (gaugeForm T g) x j -
      (MetricBundle.trivial T ℝ).forms.deriv j (gaugeForm T g) x i = 0 :=
    extDeriv_gaugeForm (hg.contMDiff x) (norm_ne_zero_iff.1 (by simp [hg.norm_eq_one])) i j
  rw [sum_valueSymbol]
  refine congrArg (fun a => WithLp.toLp 2 (Fin.cons _ a)) (funext fun i => ?_)
  simp [PropertyP.selfDual, h]

end IsGaugeBetween

end Algebra

/-- A section which is bounded by two others. -/
private theorem eLpNorm_le_add_mul {M V V' W : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup V] [NormedAddCommGroup V'] [NormedAddCommGroup W] {f : M → W} {a : M → V}
    {b : M → V'} {c d A B : ℝ≥0} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hA : eLpNorm a 2 μ ≤ A) (hB : eLpNorm b 2 μ ≤ B) (h : ∀ x, ‖f x‖ ≤ c * ‖a x‖ + d * ‖b x‖) :
    eLpNorm f 2 μ ≤ ↑(c * A + d * B) := by
  have h1 : eLpNorm (fun x => c * ‖a x‖) 2 μ = c * eLpNorm a 2 μ := by
    refine (eLpNorm_const_smul (c : ℝ) (fun x => ‖a x‖) 2 μ).trans ?_
    rw [eLpNorm_norm, Real.enorm_eq_ofReal c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have h2 : eLpNorm (fun x => d * ‖b x‖) 2 μ = d * eLpNorm b 2 μ := by
    refine (eLpNorm_const_smul (d : ℝ) (fun x => ‖b x‖) 2 μ).trans ?_
    rw [eLpNorm_norm, Real.enorm_eq_ofReal d.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine (eLpNorm_mono_real h).trans ((eLpNorm_add_le (ha.norm.const_mul _) (hb.norm.const_mul _)
    one_le_two).trans ?_)
  rw [h1, h2, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
  exact add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hB _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {u v w : M → PairSpace} {g : M → ℂ}
  {C : ℝ≥0}

/-- Functions which are bounded by the product of the two spinors. -/
private theorem eLpNorm_le_of_abs_le (hC : HasPhaseGap T (fun x => (u x).snd) C)
    (hD : S.pairs.IsEmbedded (1 + C)) {J : S.pairs.jets} (hJ : S.pairs.IsJet J.1 v) {a : M → ℝ}
    (ha : ∀ x, |a x| ≤ ‖(u x).snd‖ * ‖(v x).snd‖) :
    eLpNorm a 2 T.volume ≤ ((1 + C) * ‖J‖₊ : ℝ≥0) ∧
      eLpNorm a 4 T.volume ≤ ((1 + C) ^ 2 * ‖J‖₊ : ℝ≥0) := by
  have h (p : ℝ≥0∞) : eLpNorm a p T.volume ≤ (1 + C) • eLpNorm v p T.volume :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => (ha x).trans
      (mul_le_mul (hC.norm_le x) (WithLp.norm_snd_le _ (v x)) (norm_nonneg _) (by positivity))) p
  refine ⟨(h 2).trans (mul_le_mul_right hJ.eLpNorm_le.1 _),
    (h 4).trans ((mul_le_mul_right (hD.eLpNorm_le hJ) _).trans_eq ?_)⟩
  rw [sq, mul_assoc]
  rfl

/-- The equation of the phase has a small solution. -/
private theorem exists_isPhase (hu : S.pairs.IsSmooth u)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hD : S.pairs.IsEmbedded (1 + C)) {J : S.pairs.jets}
    (hJ : S.pairs.IsJet J.1 v) (hv : MemLp v 2 T.volume) (hδ : 32 * (1 + C) ^ 7 * ‖J‖₊ ≤ 1) :
    ∃ ξ : (MetricBundle.trivial T ℝ).jets, ‖ξ‖₊ ≤ 4 * (1 + C) ^ 2 * ‖J‖₊ ∧
      IsPhase (MetricBundle.trivial T ℝ).jetValue (MetricBundle.trivial T ℝ).jetGradient
        (fun x => ‖(u x).snd‖ ^ 2) (fun x => ⟪phase Complex.I (u x).snd, (v x).snd⟫)
        (fun x => ⟪(u x).snd, (v x).snd⟫) (((WithLp.fstL 2 ℝ _ _).comp_memLp' hv).toLp _) ξ := by
  have hu2 := (MetricBundle.isSmooth_prod.1 hu).2
  have hv2 := (MetricBundle.isSmooth_prod.1 hJ.isSmooth).2
  have h1 : 1 ≤ 1 + C := le_self_add
  have hα := (S.isParallel_plus.isSmooth hu2).contMDiff_inner hv2
  have hρ := hu2.contMDiff_inner hv2
  have hα2 := eLpNorm_le_of_abs_le hC hD hJ fun x => (abs_real_inner_le_norm
    (phase Complex.I (u x).snd) (v x).snd).trans_eq (by rw [norm_phase, Complex.norm_I, mul_one])
  have hρ2 := eLpNorm_le_of_abs_le hC hD hJ fun x => abs_real_inner_le_norm (u x).snd (v x).snd
  have h2 : ‖J‖₊ ≤ (1 + C) ^ 2 * ‖J‖₊ := le_mul_of_one_le_left zero_le (one_le_pow₀ h1)
  have h3 : (1 + C) * ‖J‖₊ ≤ (1 + C) ^ 2 * ‖J‖₊ :=
    mul_le_mul_left (le_self_pow₀ h1 two_ne_zero) _
  have h4 : (1 + C) ^ 2 * ‖J‖₊ * (32 * (1 + C) ^ 5) ≤ 1 := le_trans (le_of_eq (by ring)) hδ
  have hb : ‖((WithLp.fstL 2 ℝ _ _).comp_memLp' hv).toLp‖ ≤ ‖J‖ := by
    refine le_trans (Lp.norm_le_norm_of_ae_le ?_) (WithLp.norm_fst_le _ J.1)
    filter_upwards [((WithLp.fstL 2 ℝ _ _).comp_memLp' hv).coeFn_toLp, hJ.fst_ae_eq] with x h5 h6
    rw [h5, h6]
    exact WithLp.norm_fst_le _ (v x)
  obtain ⟨ξ, hξ, hξp⟩ := hC.exists_isPhase (δ := (1 + C) ^ 2 * ‖J‖₊)
    (b := ((WithLp.fstL 2 ℝ _ _).comp_memLp' hv).toLp _)
    ⟨hα.continuous.aestronglyMeasurable, hα2.1.trans_lt ENNReal.coe_lt_top⟩
    ⟨hρ.continuous.aestronglyMeasurable, hρ2.1.trans_lt ENNReal.coe_lt_top⟩ h4 hα2.2 hρ2.2
    (hα2.1.trans (ENNReal.coe_le_coe.2 h3)) (by exact hb.trans (NNReal.coe_le_coe.2 h2))
  refine ⟨ξ, ?_, hξp⟩
  rw [← NNReal.coe_le_coe]
  have h5 := ENNReal.toReal_le_coe_of_le_coe hα2.1
  push_cast at h5 ⊢
  refine hξ.trans ((mul_le_mul_of_nonneg_left (add_le_add hb h5) (by positivity)).trans ?_)
  nlinarith [mul_nonneg C.coe_nonneg (norm_nonneg J), norm_nonneg J,
    mul_nonneg C.coe_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg J))]

variable [T2Space M] {τ : M → ℝ}

/-- The spinor of the transform is of class `L²_1`. -/
private theorem exists_isJet_snd (hτ : IsExhaustion T.frame τ) (hu : S.pairs.IsSmooth u)
    (hb : ∀ x, ‖S.plus.gradient (fun y => (u y).snd) x‖ ≤ C)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hD : S.pairs.IsEmbedded (1 + C))
    (hg : IsGaugeBetween T u v w g) {L : (MetricBundle.trivial T ℂ).jets}
    {G : (MetricBundle.trivial T ℝ).forms.jets} {J : S.plus.jets}
    (hL : (MetricBundle.trivial T ℂ).IsJet L.1 (fun x => g x - 1))
    (hG : (MetricBundle.trivial T ℝ).forms.IsJet G.1 (gaugeForm T g))
    (hJ : S.plus.IsJet J.1 (fun x => (v x).snd)) : ∃ K : S.plus.jets,
      S.plus.IsJet K.1 (fun x => (w x).snd) ∧
        ‖K‖ ≤ 3 * (1 + C) * ‖L‖ + (2 * ‖J‖ + (1 + C) ^ 2 * (‖G‖ * ‖J‖)) := by
  have h1 (x : M) : ‖(u x).snd‖ ≤ (1 + C : ℝ≥0) ∧
      ‖S.plus.gradient (fun y => (u y).snd) x‖ ≤ (1 + C : ℝ≥0) :=
    ⟨hC.norm_le x, (hb x).trans (mod_cast le_add_self)⟩
  have h2 : S.plus.IsBounded fun x => (u x).snd := ⟨(MetricBundle.isSmooth_prod.1 hu).2, _, h1⟩
  obtain ⟨Q, hQ, hQJ⟩ := exists_isJet_circle hτ S.isParallelPairing_phase norm_phase hg.contMDiff
    hg.norm_eq_one hJ (hD.of_prod.1.eLpNorm_le hG) (hD.of_prod.2.eLpNorm_le hJ)
  have h3 := MetricBundle.norm_pairJets_le (b := 1) S.isParallelPairing_phase.flip
    (fun p z => by rw [LinearMap.flip_apply, norm_phase, NNReal.coe_one, one_mul]) h2 h1 L
  refine ⟨MetricBundle.pairJets S.isParallelPairing_phase.flip h2 L + Q, ?_, (norm_add_le _ _).trans
    (add_le_add (h3.trans_eq ?_) (hQJ.trans_eq ?_))⟩
  · simp only [hg.snd_eq]
    exact (hL.pairJet S.isParallelPairing_phase.flip h2).add hQ
  · push_cast
    ring
  · push_cast
    ring

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The gauge transformation is near one in `L²`, together with its derivative. -/
private theorem exists_phase (hE : finrank ℝ E = 4) (hu : S.pairs.IsSmooth u)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hD : S.pairs.IsEmbedded (1 + C)) {J : S.pairs.jets}
    (hJ : S.pairs.IsJet J.1 v) (hδ : 32 * (1 + C) ^ 7 * ‖J‖₊ ≤ 1) :
    ∃ g w, IsGaugeBetween T u v w g ∧ SpincBundle.fixing T u w = 0 ∧
      eLpNorm (fun x => g x - 1) 2 T.volume ≤ (4 * (1 + C) ^ 2 * ‖J‖₊ : ℝ≥0) ∧
        eLpNorm (gaugeForm T g) 2 T.volume ≤ (4 * (1 + C) ^ 2 * ‖J‖₊ : ℝ≥0) := by
  have hv : MemLp v 2 T.volume := (Lp.memLp J.1.fst).ae_eq hJ.fst_ae_eq
  choose ξ hξ hξp using exists_isPhase hu hC hD hJ hv hδ
  choose g w hg hw hgξ hγξ using exists_isGaugeBetween_of_isPhase hE hu hJ.isSmooth hv hξp
  refine ⟨g, w, hg, hw, ?_, ?_⟩
  · refine (eLpNorm_mono_ae (g := (MetricBundle.trivial T ℝ).jetValue ξ) ?_).trans
      (le_trans ?_ (ENNReal.coe_le_coe.2 hξ))
    · filter_upwards [hgξ] with x hx
      rw [hx, mul_comm]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    · rw [← Lp.enorm_def, enorm_eq_nnnorm]
      exact mod_cast WithLp.norm_fst_le _ ξ.1
  · rw [eLpNorm_congr_ae hγξ, ← Lp.enorm_def, enorm_eq_nnnorm]
    exact ENNReal.coe_le_coe.2 (le_trans (mod_cast WithLp.norm_snd_le _ ξ.1) hξ)

/-- The form of the gauge transformation is of class `L²_1`. -/
private theorem exists_isJet_gaugeForm (hτ : IsExhaustion T.frame τ)
    (hN : (MetricBundle.trivial T ℝ).forms.IsCurvatureBound C) (hu : S.pairs.IsSmooth u)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hg : IsGaugeBetween T u v w g)
    (hw : SpincBundle.fixing T u w = 0) {J : S.pairs.jets} (hJ : S.pairs.IsJet J.1 v) {a : ℝ≥0}
    (h0 : eLpNorm (fun x => g x - 1) 2 T.volume ≤ a)
    (hγ : eLpNorm (gaugeForm T g) 2 T.volume ≤ a) :
    ∃ G : (MetricBundle.trivial T ℝ).forms.jets,
      (MetricBundle.trivial T ℝ).forms.IsJet G.1 (gaugeForm T g) ∧
        ‖G‖ ≤ 4 * ‖J‖ + (1 + C) * ((1 + C) * a + ‖J‖) + (1 + 4 ^ 2 * C) * a := by
  have hs := isSmooth_gaugeForm (T := T) hg.contMDiff hg.norm_eq_one
  have hv := hJ.isSmooth.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have hg1 : AEStronglyMeasurable (fun x => g x - 1) T.volume :=
    (hg.contMDiff.continuous.sub continuous_const).aestronglyMeasurable
  have hwm : AEStronglyMeasurable (fun x => (w x).snd) T.volume :=
    (hg.isSmooth_snd hu hJ.isSmooth).stronglyMeasurable.aestronglyMeasurable
  have h1 : eLpNorm (fun x => (w x).snd) 2 T.volume ≤ ↑((1 + C) * a + 1 * ‖J‖₊) := by
    refine eLpNorm_le_add_mul hg1 hv h0 hJ.eLpNorm_le.1 fun x => ?_
    rw [hg.snd_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_phase]
      exact mul_le_mul_of_nonneg_right (hC.norm_le x) (norm_nonneg _)
    · rw [norm_phase, hg.norm_eq_one, mul_one, NNReal.coe_one, one_mul]
      exact WithLp.norm_snd_le _ _
  have h2 : eLpNorm (fun x => ∑ k, valueSymbol ℝ k
      ((MetricBundle.trivial T ℝ).forms.deriv k (gaugeForm T g) x)) 2 T.volume ≤
        ↑(4 * ‖J‖₊ + (1 + C) * ((1 + C) * a + 1 * ‖J‖₊)) := by
    refine eLpNorm_le_add_mul hJ.isSmooth.stronglyMeasurable_gradient.aestronglyMeasurable hwm
      hJ.eLpNorm_le.2 h1 fun x => ?_
    have h3 (r : ℝ) : ‖(WithLp.toLp 2 (Fin.cons r 0) : PiLp 2 fun _ : Fin 4 => ℝ)‖ = ‖r‖ := by
      simp [PiLp.norm_eq_of_L2, Fin.sum_univ_succ, Real.sqrt_sq_eq_abs]
    rw [hg.sum_valueSymbol_gaugeForm, hg.divergence_gaugeForm hJ.isSmooth hw, h3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖S.pairs.gradient v x‖
        fun i _ => ?_).trans_eq (by simp))
      refine (PiLp.norm_apply_le _ i).trans (le_trans ?_ (PiLp.norm_apply_le _ i))
      rw [MetricBundle.gradient_apply, MetricBundle.deriv_prod (hJ.isSmooth.isDiffAt x)]
      exact WithLp.norm_fst_le _ (WithLp.toLp 2 (_, _))
    · refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_phase, Complex.norm_I, mul_one]
      exact hC.norm_le x
  have h3 : MemLp (gaugeForm T g) 2 T.volume :=
    ⟨hs.stronglyMeasurable.aestronglyMeasurable, hγ.trans_lt ENNReal.coe_lt_top⟩
  have h4 : MemLp (fun x => ∑ k, valueSymbol ℝ k
      ((MetricBundle.trivial T ℝ).forms.deriv k (gaugeForm T g) x)) 2 T.volume :=
    ⟨(Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      (valueSymbol ℝ k).continuous.comp_stronglyMeasurable
        (hs.stronglyMeasurable_deriv k)).aestronglyMeasurable, h2.trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨G, hG, hGa⟩ :=
    (MetricBundle.trivial T ℝ).isParallelSymbol_valueSymbol.exists_isJet_norm_le
      isDiracSymbol_valueSymbol hτ hN hs h3.coeFn_toLp h4.coeFn_toLp
  refine ⟨G, hG, hGa.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ?_))⟩
  · rw [Lp.norm_toLp]
    refine (ENNReal.toReal_le_coe_of_le_coe h2).trans_eq ?_
    push_cast
    ring
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_coe_of_le_coe hγ
  · positivity

private theorem form_le {a c j : ℝ} (ha : 1 ≤ a) (hc : c ≤ a) (hj : 0 ≤ j) :
    4 * j + a * (a * (4 * a ^ 2 * j) + j) + (1 + 4 ^ 2 * c) * (4 * a ^ 2 * j) ≤
      2 ^ 7 * a ^ 4 * j := by
  have hp {m n : ℕ} (h : m ≤ n) : a ^ m * j ≤ a ^ n * j :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha h) hj
  have h1 : c * (a ^ 2 * j) ≤ a * (a ^ 2 * j) := mul_le_mul_of_nonneg_right hc (by positivity)
  linarith [hp (show 0 ≤ 4 by simp), hp (show 1 ≤ 4 by simp), hp (show 2 ≤ 4 by simp),
    hp (show 3 ≤ 4 by simp)]

private theorem spinor_le {a j l g k : ℝ} (ha : 1 ≤ a) (hj : 0 ≤ j) (hδ : 32 * a ^ 7 * j ≤ 1)
    (hl : l ≤ 2 ^ 3 * a ^ 2 * j) (hg : g ≤ 2 ^ 7 * a ^ 4 * j) (hk0 : 0 ≤ k) (hk : k ≤ j) :
    3 * a * l + (2 * k + a ^ 2 * (g * k)) ≤ 2 ^ 5 * a ^ 3 * j := by
  have hp {m n : ℕ} (h : m ≤ n) : a ^ m * j ≤ a ^ n * j :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha h) hj
  have h1 : a ^ 2 * (g * k) ≤ 4 * j := by
    calc a ^ 2 * (g * k) ≤ a ^ 2 * (2 ^ 7 * a ^ 4 * j * j) := by gcongr
      _ = 2 ^ 7 * (a ^ 6 * j) * j := by ring
      _ ≤ 4 * j := by
        refine mul_le_mul_of_nonneg_right ?_ hj
        linarith [hp (show 6 ≤ 7 by simp)]
  have h2 : a * l ≤ a * (2 ^ 3 * a ^ 2 * j) := mul_le_mul_of_nonneg_left hl (by positivity)
  linarith [hp (show 0 ≤ 3 by simp)]

/-- **Gauge fixing near an irreducible pair**: the gauge transformation, its form and the spinor of
the transform are small. -/
theorem exists_isGaugeBetween_parts (hE : finrank ℝ E = 4) (hτ : IsExhaustion T.frame τ)
    (hN : (MetricBundle.trivial T ℝ).forms.IsCurvatureBound C) (hu : S.pairs.IsSmooth u)
    (hb : ∀ x, ‖S.plus.gradient (fun y => (u y).snd) x‖ ≤ C)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hD : S.pairs.IsEmbedded (1 + C)) {J : S.pairs.jets}
    (hJ : S.pairs.IsJet J.1 v) (hδ : 32 * (1 + C) ^ 7 * ‖J‖ ≤ 1) : ∃ g w,
      IsGaugeBetween T u v w g ∧ SpincBundle.fixing T u w = 0 ∧
        ∃ (L : (MetricBundle.trivial T ℂ).jets) (G : (MetricBundle.trivial T ℝ).forms.jets)
          (K : S.plus.jets), (MetricBundle.trivial T ℂ).IsJet L.1 (fun x => g x - 1) ∧
            (MetricBundle.trivial T ℝ).forms.IsJet G.1 (gaugeForm T g) ∧
            S.plus.IsJet K.1 (fun x => (w x).snd) ∧ ‖L‖ ≤ 2 ^ 3 * (1 + C) ^ 2 * ‖J‖ ∧
              ‖G‖ ≤ 2 ^ 7 * (1 + C) ^ 4 * ‖J‖ ∧ ‖K‖ ≤ 2 ^ 5 * (1 + C) ^ 3 * ‖J‖ := by
  choose g w hg hw h0 hγ using exists_phase hE hu hC hD hJ (by exact_mod_cast hδ)
  choose L hL hLJ using exists_isJet_sub_one hτ hg.contMDiff hg.norm_eq_one h0 hγ
  choose G hG hGJ using exists_isJet_gaugeForm hτ hN hu hC hg hw hJ h0 hγ
  choose Jψ hJψ hJψJ using hJ.exists_parts.2
  choose K hK hKJ using exists_isJet_snd hτ hu hb hC hD hg hL hG hJψ
  have hA : (1 : ℝ) ≤ 1 + C := le_add_of_nonneg_right C.2
  push_cast at hLJ hGJ
  have e1 : ‖L‖ ≤ 2 ^ 3 * (1 + C) ^ 2 * ‖J‖ := hLJ.trans_eq (by ring)
  have e2 := hGJ.trans (form_le hA (le_add_of_nonneg_left zero_le_one) (norm_nonneg J))
  exact ⟨g, w, hg, hw, L, G, K, hL, hG, hK, e1, e2, hKJ.trans
    (spinor_le hA (norm_nonneg J) hδ e1 e2 (norm_nonneg Jψ) hJψJ)⟩

/-- **Gauge fixing near an irreducible pair** for pairs of class `L²_1`. -/
theorem exists_isGaugeBetween (hE : finrank ℝ E = 4) (hτ : IsExhaustion T.frame τ)
    (hN : (MetricBundle.trivial T ℝ).forms.IsCurvatureBound C) (hu : S.pairs.IsSmooth u)
    (hb : ∀ x, ‖S.plus.gradient (fun y => (u y).snd) x‖ ≤ C)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hC' : S.pairs.IsEmbedded C) {J : S.pairs.jets}
    (hJ : S.pairs.IsJet J.1 v) (hδ : 32 * (1 + C) ^ 7 * ‖J‖ ≤ 1) : ∃ g w,
      IsGaugeBetween T u v w g ∧ SpincBundle.fixing T u w = 0 ∧
        MemLp (fun x => g x - 1) 2 T.volume ∧
        ∃ J' : S.pairs.jets, S.pairs.IsJet J'.1 w ∧ ‖J'‖ ≤ 2 ^ 8 * (1 + C) ^ 4 * ‖J‖ := by
  choose g w hg hw L G K hL hG hK hLJ hGJ hKJ using exists_isGaugeBetween_parts hE hτ hN hu hb hC
    (fun L => (hC' L).trans (mul_le_mul_left (mod_cast le_add_self) _)) hJ hδ
  choose Jb hJb hJbJ using hJ.exists_parts.1
  have h1 := hJb.sub hG
  simp only [← hg.fst_eq] at h1
  choose J' hJ' hJJ' using MetricBundle.IsJet.exists_prod (J := Jb - G) h1 hK
  refine ⟨g, w, hg, hw, (Lp.memLp _).ae_eq hL.fst_ae_eq, J', hJ', hJJ'.trans ?_⟩
  have hA : (1 : ℝ) ≤ 1 + C := le_add_of_nonneg_right C.2
  have hp {m n : ℕ} (h : m ≤ n) : (1 + C : ℝ) ^ m * ‖J‖ ≤ (1 + C) ^ n * ‖J‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA h) (norm_nonneg J)
  linarith [norm_sub_le Jb G, norm_nonneg J, hp (show 0 ≤ 4 by simp), hp (show 3 ≤ 4 by simp)]

end FurtherProofs.MonopoleKnot
