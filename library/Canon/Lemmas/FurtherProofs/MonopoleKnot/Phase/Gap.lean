/-
The gap of a spinor which is not zero far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Potential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Basic

/-!
# The gap of a spinor which is not zero far out

On a manifold with cylindrical ends the operator `d*d + |φ|²` has a gap if the slices of the spinor
`φ` on the ends are close to functions which are not zero on any component.  The constant does not
depend on the spinor.  If there is a gap, then a gauge transformation between two pairs near a given
one differs from one by a square integrable function.

## Main results

* `FurtherProofs.MonopoleKnot.exists_hasPhaseGap`: a gap far out is a gap.
* `FurtherProofs.MonopoleKnot.HasPhaseGap.memLp`: bounded functions which are square integrable.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_hasPhaseGap`: spinors with limits which are not
  zero.
* `FurtherProofs.InstantonKnot.IsEndSystem.memLp_sub_one`: gauge transformations between near
  pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsExhaustion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4} {C : ℝ≥0}

/-- **A gap far out is a gap.** -/
theorem exists_hasPhaseGap [SigmaCompactSpace M] {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {t : ℝ}
    (ht : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, t + 1 < τ x)
    (hemb : (MetricBundle.trivial T ℝ).IsEmbedded C) : ∃ D : ℝ≥0, ∀ φ : M → ℍ[ℝ],
      StronglyMeasurable φ → (∀ x, ‖φ x‖ ^ 2 ≤ C) →
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
        eLpNorm f 2 (T.volume.restrict {x | t < τ x}) ≤
          C * (eLpNorm ((MetricBundle.trivial T ℝ).gradient f) 2 T.volume +
            eLpNorm (fun x => f x • φ x) 2 T.volume)) → HasPhaseGap T φ D := by
  obtain ⟨D, hD⟩ := (MetricBundle.trivial T ℝ).exists_eLpNorm_le_add hτ ht
  set K : ℝ≥0 := D * (1 + C)
  refine ⟨C + (2 * K ^ 2 + 1), fun φ hφ hφC hC => ?_⟩
  set F := MetricBundle.trivial T ℝ
  have hL : MemLp (fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight (φ x)) ∞ T.volume := by
    refine memLp_top_of_bound (E := ℝ →L[ℝ] ℍ[ℝ]) ?_ (1 + C) (ae_of_all _ fun x => ?_)
    · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℍ[ℝ]
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_stronglyMeasurable hφ).aestronglyMeasurable
    · rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul]
      nlinarith [hφC x, sq_nonneg (‖φ x‖ - 1)]
  set B := fieldMulL T.volume _ hL ∘L F.jetValue
  have hB (J : F.jets) : B J =ᵐ[T.volume] fun x => F.jetValue J x • φ x :=
    coeFn_fieldMulL hL (F.jetValue J)
  have h1 (J : F.jets) : ‖F.jetValue J‖ₑ ≤ K * (‖F.jetGradient J‖ₑ + ‖B J‖ₑ) := by
    refine MetricBundle.jets_induction
      (P := fun J => ‖F.jetValue J‖ₑ ≤ K * (‖F.jetGradient J‖ₑ + ‖B J‖ₑ))
      (isClosed_le F.jetValue.continuous.enorm ((ENNReal.continuous_const_mul
        ENNReal.coe_ne_top).comp (F.jetGradient.continuous.enorm.add B.continuous.enorm)))
      (fun J f hf hJ => ?_) J
    have h2 : B J =ᵐ[T.volume] fun x => f x • φ x := by
      filter_upwards [hB J, hJ.fst_ae_eq] with x h3 h4
      exact h3.trans (congrArg (· • φ x) h4)
    rw [Lp.enorm_def (B J), eLpNorm_congr_ae h2,
      (Lp.enorm_def (F.jetGradient J)).trans (eLpNorm_congr_ae hJ.snd_ae_eq),
      (Lp.enorm_def (F.jetValue J)).trans (eLpNorm_congr_ae hJ.fst_ae_eq)]
    refine (hD f hJ.isSmooth hf).trans ?_
    rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    exact mul_le_mul' le_rfl (add_le_add le_self_add
      (hC f (MetricBundle.isSmooth_trivial.1 hJ.isSmooth) hf))
  have h2 (J : F.jets) : ‖B J‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 * F.jetValue J x ^ 2 ∂T.volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hB J] with x hx
    rw [hx, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  refine ⟨(hφ.norm.pow 2).aestronglyMeasurable, fun x => sq_nonneg _, fun x =>
    (hφC x).trans (mod_cast le_self_add), fun J => ⟨WithLp.norm_fst_le _ J.1,
      WithLp.norm_snd_le _ J.1⟩, fun J => (hemb J).trans
        (mul_le_mul' (mod_cast le_self_add) le_rfl), fun (J : F.jets) => ?_⟩
  have h3 : ‖F.jetValue J‖ ≤ K * (‖F.jetGradient J‖ + ‖B J‖) := by
    simpa [ENNReal.toReal_add] using ENNReal.toReal_mono (by finiteness) (h1 J)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h5 := mul_le_mul_of_nonneg_left
    (add_sq_le (a := ‖F.jetGradient J‖) (b := ‖B J‖)) (sq_nonneg (K : ℝ))
  have h6 := mul_nonneg C.coe_nonneg
    (add_nonneg (sq_nonneg ‖F.jetGradient J‖) (sq_nonneg ‖B J‖))
  rw [← h2, show ‖J‖ ^ 2 = ‖F.jetValue J‖ ^ 2 + ‖F.jetGradient J‖ ^ 2 from
    WithLp.prod_norm_sq_eq_of_L2 J.1]
  change _ ≤ _ * (‖F.jetGradient J‖ ^ 2 + ‖B J‖ ^ 2)
  push_cast
  linarith [sq_nonneg ‖B J‖, mul_pow (K : ℝ) (‖F.jetGradient J‖ + ‖B J‖) 2]

/-- **Bounded functions are square integrable** if their derivatives and their products with the
spinor are so. -/
theorem HasPhaseGap.memLp {φ : M → ℍ[ℝ]} (hC : HasPhaseGap T φ C) {χ : ℕ → M → ℝ}
    (hχ : T.IsSlowCutoff χ) {f b : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf1 : ∀ x, ‖f x‖ ≤ 1)
    (hd : MemLp ((MetricBundle.trivial T ℝ).gradient f) 2 T.volume) (hb : MemLp b 2 T.volume)
    (hfb : ∀ x, ‖φ x‖ * ‖f x‖ ≤ b x) : MemLp f 2 T.volume := by
  have hs : (MetricBundle.trivial T ℝ).IsSmooth f := MetricBundle.isSmooth_trivial.2 hf
  choose J hJ using fun m =>
    (hs.smul (hχ.contMDiff m)).exists_isJet (hχ.hasCompactSupport m).smul_right
  obtain ⟨h1, -, h2⟩ := hχ.convergesInMean_tensorDeriv hf.continuous.aestronglyMeasurable hf1
  set R := (eLpNorm ((MetricBundle.trivial T ℝ).gradient f) 2 T.volume + 1).toReal
  have h3 : ∀ᶠ m in atTop, ‖(MetricBundle.trivial T ℝ).jetGradient (J m)‖ ≤ R := by
    filter_upwards [h2.eventually_le_const zero_lt_one] with m hm
    rw [sub_zero] at hm
    have h4 : (MetricBundle.trivial T ℝ).jetGradient (J m) =ᵐ[T.volume] fun x =>
        χ m x • (MetricBundle.trivial T ℝ).gradient f x + T.tensorDeriv ℝ (χ m) x (f x) :=
      (hJ m).snd_ae_eq.trans (ae_of_all _ fun x => MetricBundle.gradient_smul
        ((hχ.contMDiff m).mdifferentiableAt (by simp)) (hs.isDiffAt x))
    rw [Lp.norm_def, eLpNorm_congr_ae h4]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hd.2.ne, ENNReal.one_ne_top⟩)
      ((eLpNorm_add_le ((hχ.contMDiff m).continuous.aestronglyMeasurable.smul hd.1) (h1 m).1
        one_le_two).trans (add_le_add (eLpNorm_mono fun x => ?_) hm))
    rw [Pi.smul_apply', norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ.abs_le_one m x)
  have h4 : ∀ᶠ m in atTop, eLpNorm (fun x => χ m x • f x) 2 T.volume ≤
      ENNReal.ofReal √(C * (R ^ 2 + ∫ x, b x ^ 2 ∂T.volume)) := by
    filter_upwards [h3] with m hm
    have h5 : ∫ x, ‖φ x‖ ^ 2 * (MetricBundle.trivial T ℝ).jetValue (J m) x ^ 2 ∂T.volume ≤
        ∫ x, b x ^ 2 ∂T.volume := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hb.integrable_sq ?_
      filter_upwards [(hJ m).fst_ae_eq] with x hx
      rw [show (MetricBundle.trivial T ℝ).jetValue (J m) x = χ m x • f x from hx,
        ← sq_abs (_ • _), ← mul_pow, abs_smul]
      exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (abs_nonneg _) (hχ.abs_le_one m x)) (norm_nonneg _)).trans (hfb x)) 2
    have h6 := (hC.sq_norm_le (J m)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hm 2) h5) C.coe_nonneg)
    rw [← eLpNorm_congr_ae (hJ m).fst_ae_eq, ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hC.norm_le (J m)).1.trans (Real.le_sqrt_of_sq_le h6))
  refine ⟨hf.continuous.aestronglyMeasurable, (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m =>
    ((hχ.contMDiff m).continuous.smul hf.continuous).aestronglyMeasurable) f
      (ae_of_all _ fun x => ?_)).trans_lt ((liminf_le_of_frequently_le' h4.frequently).trans_lt
        ENNReal.ofReal_lt_top)⟩
  simpa using (hχ.tendsto x).smul_const (f x)

end FurtherProofs.MonopoleKnot

namespace FurtherProofs.InstantonKnot.IsEndSystem

open MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4}
  {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → T.End J} {C : ℝ≥0}

/-- **Spinors with limits which are not zero** have a gap: the lengths of the slices on the ends are
close to continuous functions which are not zero on any component. -/
theorem exists_hasPhaseGap [SigmaCompactSpace M] (h : IsEndSystem τ Φ)
    (ht : ∀ (t : ℝ) (U : Set M), IsClopen U → U.Nonempty → ∃ x ∈ U, t < τ x)
    (hemb : (MetricBundle.trivial T ℝ).IsEmbedded C) {ℓ : ∀ k, (Φ k).Slice → ℝ}
    (hc : ∀ k, Continuous (ℓ k))
    (h0 : ∀ k (U : Set (Φ k).Slice), IsClopen U → U.Nonempty → ∃ y ∈ U, ℓ k y ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, ∃ D : ℝ≥0, ∀ φ : M → ℍ[ℝ], StronglyMeasurable φ →
      (∀ x, ‖φ x‖ ^ 2 ≤ C) → (∀ k s, t < (Φ k).sign * s → ∀ y,
        |‖φ ((Φ k).map (s, y))‖ - ℓ k y| ≤ δ) → HasPhaseGap T φ D := by
  choose c hcℓ using fun k => (Φ k).frame.exists_eLpNorm_le (hc k) (h0 k)
  obtain ⟨K, hK⟩ := Finite.exists_le c
  refine ⟨(K + 1 : ℝ)⁻¹, by positivity, fun t => ?_⟩
  obtain ⟨D, hD⟩ := MonopoleKnot.exists_hasPhaseGap h.isExhaustion (t := max t 0) (ht _)
    (C := C + K * 2) fun J => (hemb J).trans (mul_le_mul' (mod_cast le_self_add) le_rfl)
  refine ⟨D, fun φ hφ hφC hφℓ => hD φ hφ (fun x => (hφC x).trans (mod_cast le_self_add))
    fun f hf _ => ?_⟩
  have hG1 : AEStronglyMeasurable (fun x => ‖(MetricBundle.trivial T ℝ).gradient f x‖) T.volume :=
    (MetricBundle.isSmooth_trivial.2 hf).stronglyMeasurable_gradient.norm.aestronglyMeasurable
  have hG2 : AEStronglyMeasurable (fun x => ‖f x • φ x‖) T.volume :=
    (hf.continuous.stronglyMeasurable.smul hφ).norm.aestronglyMeasurable
  have h1 := h.eLpNorm_le (C := K * 2) (le_max_right t 0) hf.continuous.aestronglyMeasurable
    (hG1.add hG2) fun k s hs => by
      have hs0 := (le_max_right t 0).trans_lt hs
      have hm : Continuous fun y => (Φ k).map (s, y) := (Φ k).map.continuousOn.comp_continuous
        (by fun_prop) fun y => ((Φ k).mem_source_map _).2 hs0
      refine (hcℓ k (fun y => ‖φ ((Φ k).map (s, y))‖)
        (hφ.comp_measurable hm.measurable).norm.aestronglyMeasurable (fun y => ?_) _
          ((Φ k).contMDiff_comp_slice hf hs0)).trans ?_
      · exact (mul_le_mul (NNReal.coe_le_coe.2 (hK k)) (hφℓ k s ((le_max_left t 0).trans_lt hs) y)
          (abs_nonneg _) K.coe_nonneg).trans
            (mul_inv_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity))
      · rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc, two_mul]
        refine mul_le_mul' (mod_cast hK k) (add_le_add (eLpNorm_mono fun y => ?_)
          (eLpNorm_mono fun y => ?_))
        · exact ((Φ k).norm_gradient_slice_le hf hs0 y).trans
            ((le_add_of_nonneg_right (norm_nonneg _)).trans (Real.le_norm_self _))
        · rw [norm_mul, norm_norm, mul_comm, ← norm_smul]
          exact (le_add_of_nonneg_left (norm_nonneg _)).trans (Real.le_norm_self _)
  refine (h1.trans (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))).trans
    (mul_le_mul' (mod_cast le_add_self) ((eLpNorm_add_le hG1 hG2 one_le_two).trans_eq ?_))
  rw [eLpNorm_norm, eLpNorm_norm]

/-- **Gauge transformations between near pairs tend to one on the ends.** -/
theorem memLp_sub_one (h : IsEndSystem τ Φ) {u : M → PairSpace}
    (hC : HasPhaseGap T (fun x => (u x).snd) C) {v w : M → PairSpace} (hv : MemLp v 2 T.volume)
    (hw : MemLp w 2 T.volume) {g : M → ℂ} (hg : IsGaugeBetween T u v w g) :
    MemLp (fun x => g x - 1) 2 T.volume := by
  obtain ⟨χ, hχ⟩ := h.exists_isSlowCutoff
  have hb : MemLp (fun x => ‖v x‖ + ‖w x‖) 2 T.volume := hv.norm.add hw.norm
  have h1 (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖ / 2) :
      MemLp (fun x => L (g x - 1)) 2 T.volume := by
    have hs : ContMDiff I 𝓘(ℝ) ∞ fun x => L (g x - 1) :=
      L.contMDiff.comp (hg.contMDiff.sub contMDiff_const)
    have h2 (x : M) : (MetricBundle.trivial T ℝ).gradient (fun x => L (g x - 1)) x =
        L (Complex.I * g x) • gaugeForm T g x := by
      have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) g x := hg.contMDiff.mdifferentiableAt (by simp)
      ext i
      rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
      refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.frame i x))
        ((L.hasFDerivAt.comp (g x) ((hasFDerivAt_id (g x)).sub_const 1)).hasMFDerivAt.comp x
          hd.hasMFDerivAt).mfderiv).trans ((congrArg L (frameDeriv_eq_gaugeForm_smul hd
            (Eventually.of_forall hg.norm_eq_one) i)).trans ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    refine hC.memLp hχ hs (fun x => ?_) (hb.mono (MetricBundle.isSmooth_trivial.2
      hs).stronglyMeasurable_gradient.aestronglyMeasurable (ae_of_all _ fun x => ?_)) hb fun x => ?_
    · refine (hL _).trans ?_
      have h3 := norm_sub_le (g x) 1
      rw [hg.norm_eq_one, norm_one] at h3
      linarith
    · have h3 : gaugeForm T g x = (v x).fst - (w x).fst := by rw [hg.fst_eq, sub_sub_cancel]
      have h4 : ‖L (Complex.I * g x)‖ ≤ 1 := by
        refine (hL _).trans ?_
        rw [norm_mul, hg.norm_eq_one, Complex.norm_I]
        norm_num
      rw [h2, norm_smul, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), h3]
      exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans ((norm_sub_le (v x).fst
        (w x).fst).trans (add_le_add (WithLp.norm_fst_le _ (v x)) (WithLp.norm_fst_le _ (w x))))
    · calc ‖(u x).snd‖ * ‖L (g x - 1)‖ ≤ ‖(u x).snd‖ * ‖g x - 1‖ := by
            refine mul_le_mul_of_nonneg_left ((hL _).trans ?_) (norm_nonneg _)
            linarith [norm_nonneg (g x - 1)]
        _ = ‖(w x).snd - phase (g x) (v x).snd‖ := by
            rw [hg.snd_eq, add_sub_cancel_right, norm_phase]
        _ ≤ ‖w x‖ + ‖v x‖ := by
            refine (norm_sub_le _ _).trans (add_le_add (WithLp.norm_snd_le _ _) ?_)
            rw [norm_phase, hg.norm_eq_one, mul_one]
            exact WithLp.norm_snd_le _ _
        _ = _ := add_comm _ _
  have h2 (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) : MemLp (fun x => L (g x - 1)) 2 T.volume := by
    have h3 := (h1 ((2 : ℝ)⁻¹ • L) fun z => ?_).const_mul 2
    · simpa using h3
    · rw [smul_apply, norm_smul, norm_inv, Real.norm_ofNat, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hL z) zero_le_two
  exact memLp_re_im_iff.1
    ⟨h2 Complex.reCLM Complex.abs_re_le_norm, h2 Complex.imCLM Complex.abs_im_le_norm⟩

end FurtherProofs.InstantonKnot.IsEndSystem
