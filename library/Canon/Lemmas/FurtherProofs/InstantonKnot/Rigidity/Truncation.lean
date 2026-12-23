/-
Sections with small derivatives on closed manifolds, divided by their length.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FourthPower
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.RealForms

/-!
# Truncation of sections

A smooth section with small derivatives has nearly constant length.  So the quotient by its length,
made smooth at the zeros, has length at most one, nearly everywhere nearly one, and small
derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.exists_truncation`: the quotient.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_integral_sub_sq_le`: the inequality of Poincaré
  for smooth functions.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_truncation`: the quotient on a closed manifold.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : M → V}

/-- **Truncation.**  The quotient of a section by its length, made smooth at the zeros. -/
theorem MetricBundle.IsSmooth.exists_truncation (hf : F.IsSmooth f) {τ : ℝ} (hτ : 0 < τ) :
    ∃ v : M → ℝ, ∃ g, ContMDiff I 𝓘(ℝ) ∞ v ∧ F.IsSmooth g ∧ ∀ x, τ ≤ v x ∧
      v x ^ 2 = τ ^ 2 + ‖f x‖ ^ 2 ∧ v x ^ 2 * (1 - ‖g x‖ ^ 2) = τ ^ 2 ∧
      ‖(MetricBundle.trivial T ℝ).gradient v x‖ ≤ ‖F.gradient f x‖ ∧
      ‖F.gradient g x‖ ≤ 2 / τ * ‖F.gradient f x‖ := by
  set v : M → ℝ := fun x => √(τ ^ 2 + ‖f x‖ ^ 2) with hvd
  have h0 (x : M) : 0 < τ ^ 2 + ‖f x‖ ^ 2 := by positivity
  have hsq (x : M) : v x ^ 2 = τ ^ 2 + ‖f x‖ ^ 2 := Real.sq_sqrt (h0 x).le
  have hτv (x : M) : τ ≤ v x := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hv0 (x : M) : 0 < v x := hτ.trans_le (hτv x)
  have hv : ContMDiff I 𝓘(ℝ) ∞ v := fun x =>
    ContDiffAt.comp_contMDiffAt (f := fun x => τ ^ 2 + ‖f x‖ ^ 2) (Real.contDiffAt_sqrt (h0 x).ne')
      (contMDiff_const.add hf.contMDiff_norm_sq).contMDiffAt
  have hg : F.IsSmooth fun x => (v x)⁻¹ • f x := hf.smul (hv.inv₀ fun x => (hv0 x).ne')
  have hfg (x : M) : v x • (v x)⁻¹ • f x = f x := smul_inv_smul₀ (hv0 x).ne' _
  refine ⟨v, _, hv, hg, fun x => ⟨hτv x, hsq x, ?_, ?_⟩⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (hv0 x).le, mul_pow, mul_sub, ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ (hv0 x).ne', hsq]
    ring
  have hle : ‖f x‖ ≤ v x := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  -- the derivative of the length
  have h1 (i : Fin n) : |frameDeriv T.frame i v x| ≤ ‖F.deriv i f x‖ := by
    have h2 := frameDeriv_fun_mul T.frame i (hv.mdifferentiable (by simp) x)
      (hv.mdifferentiable (by simp) x)
    have h3 := MetricBundle.frameDeriv_inner (i := i) (hf.isDiffAt x) (hf.isDiffAt x)
    have h4 := frameDeriv_fun_add T.frame i (x := x) (mdifferentiableAt_const (c := τ ^ 2))
      (hf.contMDiff_norm_sq.mdifferentiable (by simp) x)
    have h5 : (fun y => v y * v y) = fun y => τ ^ 2 + ‖f y‖ ^ 2 := funext fun y => by rw [← hsq, sq]
    simp only [real_inner_self_eq_norm_sq] at h3
    rw [frameDeriv_fun_const, zero_add, h3, real_inner_comm, ← two_mul, ← h5, h2, mul_comm _ (v x),
      ← two_mul] at h4
    have h6 := (congrArg abs (mul_left_cancel₀ two_ne_zero h4)).trans_le
      (abs_real_inner_le_norm _ _)
    rw [abs_mul, abs_of_pos (hv0 x)] at h6
    refine le_of_mul_le_mul_left (h6.trans ?_) (hv0 x)
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h2 : ‖(MetricBundle.trivial T ℝ).gradient v x‖ ≤ ‖F.gradient f x‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
    exact h1 i
  refine ⟨h2, ?_⟩
  have h3 := MetricBundle.gradient_smul (hv.mdifferentiable (by simp) x) (hg.isDiffAt x)
  simp only [hfg] at h3
  set g := fun x => (v x)⁻¹ • f x
  have hg1 : ‖g x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hv0 x).le]
    exact inv_mul_le_one_of_le₀ hle (hv0 x).le
  have h4 : ‖T.tensorDeriv V v x (g x)‖ ≤ ‖F.gradient f x‖ := by
    refine le_trans ?_ h2
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [T.tensorDeriv_apply, norm_smul, MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
    exact mul_le_of_le_one_right (norm_nonneg _) hg1
  have h5 : v x * ‖F.gradient g x‖ ≤ 2 * ‖F.gradient f x‖ := by
    have h6 := norm_sub_le (F.gradient f x) (T.tensorDeriv V v x (g x))
    rw [h3, add_sub_cancel_right, ← h3, norm_smul, Real.norm_of_nonneg (hv0 x).le] at h6
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hτv x) (norm_nonneg _)).trans h5

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- **The inequality of Poincaré** for smooth functions. -/
theorem MetricFrame.exists_integral_sub_sq_le (T : MetricFrame I M n) :
    ∃ C, 0 ≤ C ∧ ∀ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v →
      ∫ x, (v x - ⨍ y, v y ∂T.volume) ^ 2 ∂T.volume ≤
        C * ∫ x, ‖(MetricBundle.trivial T ℝ).gradient v x‖ ^ 2 ∂T.volume := by
  obtain ⟨C, hC, h⟩ := T.exists_norm_sq_le_jetGradient
  refine ⟨C, hC, fun v hv => ?_⟩
  set c := ⨍ y, v y ∂T.volume with hc
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  have hw : (MetricBundle.trivial T ℝ).IsSmooth fun x => v x - c :=
    MetricBundle.isSmooth_trivial.2 (hv.sub contMDiff_const)
  obtain ⟨J, hJ⟩ := hw.exists_isJet (HasCompactSupport.of_compactSpace _)
  have e1 : (MetricBundle.trivial T ℝ).jetValue J =ᵐ[T.volume] fun x => v x - c := hJ.fst_ae_eq
  have e2 : (MetricBundle.trivial T ℝ).jetGradient J =ᵐ[T.volume]
      (MetricBundle.trivial T ℝ).gradient fun x => v x - c := hJ.snd_ae_eq
  have h1 := h J ?_
  · have h2 (x : M) : (MetricBundle.trivial T ℝ).gradient (fun x => v x - c) x =
        (MetricBundle.trivial T ℝ).gradient v x := PiLp.ext fun i => by
      simp only [MetricBundle.gradient_apply, MetricBundle.deriv_trivial, sub_eq_add_neg]
      rw [frameDeriv_fun_add _ _ (hv.mdifferentiable (by simp) x) mdifferentiableAt_const,
        frameDeriv_fun_const, add_zero]
    rw [PropertyP.norm_sq_eq_integral e1, PropertyP.norm_sq_eq_integral e2] at h1
    simpa only [h2, Real.norm_eq_abs, sq_abs] using h1
  · have hi : Integrable v T.volume :=
      hv.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_congr_ae e1, integral_sub hi (integrable_const _), integral_const, hc,
      average_eq, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀, sub_self]
    exact (measureReal_ne_zero_iff).2 (isOpen_univ.measure_ne_zero _ univ_nonempty)

/-- **Truncation on closed manifolds.**  For a section with small derivatives whose length is one in
the mean, the quotient has nearly everywhere nearly the length one. -/
theorem MetricFrame.exists_truncation (T : MetricFrame I M n) : ∃ C, 0 ≤ C ∧
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (F : MetricBundle T V) {f : M → V}, F.IsSmooth f →
      ∫ x, ‖f x‖ ^ 2 ∂T.volume = T.volume.real univ →
      C * ∫ x, ‖F.gradient f x‖ ^ 2 ∂T.volume ≤ T.volume.real univ → ∀ τ > 0,
      ∃ g, F.IsSmooth g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
        ∫ x, (1 - ‖g x‖ ^ 2) ∂T.volume ≤
          16 * τ ^ 2 * T.volume.real univ + C * ∫ x, ‖F.gradient f x‖ ^ 2 ∂T.volume ∧
        ∫ x, ‖F.gradient g x‖ ^ 2 ∂T.volume ≤
          (2 / τ) ^ 2 * ∫ x, ‖F.gradient f x‖ ^ 2 ∂T.volume := by
  obtain ⟨C, hC0, hC⟩ := T.exists_integral_sub_sq_le
  refine ⟨16 * C, by positivity, fun {V} _ _ _ F f hf h1 h2 τ hτ => ?_⟩
  obtain ⟨v, g, hv, hg, h⟩ := hf.exists_truncation hτ
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  have hi {u : M → ℝ} (hu : Continuous u) : Integrable u T.volume :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf' := (MetricBundle.isSmooth_gradient hf).contMDiff_norm_sq.continuous
  have hg' := (MetricBundle.isSmooth_gradient hg).contMDiff_norm_sq.continuous
  have hvol : 0 < T.volume.real univ :=
    measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff).2 (isOpen_univ.measure_ne_zero _
      univ_nonempty))
  set N := ∫ x, ‖F.gradient f x‖ ^ 2 ∂T.volume with hN
  set c := ⨍ y, v y ∂T.volume with hc
  have hvc : Continuous fun x => (v x - c) ^ 2 := (hv.continuous.sub continuous_const).pow 2
  have h3 : ∫ x, (v x - c) ^ 2 ∂T.volume ≤ C * N := by
    refine (hC v hv).trans (mul_le_mul_of_nonneg_left (integral_mono (hi
      (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2
        hv)).contMDiff_norm_sq.continuous) (hi hf') fun x => ?_) hC0)
    exact pow_le_pow_left₀ (norm_nonneg _) (h x).2.2.2.1 2
  have hg1 (x : M) : ‖g x‖ ^ 2 ≤ 1 := by
    have h4 := (h x).2.2.1
    have h5 : 0 < v x ^ 2 := pow_pos (hτ.trans_le (h x).1) 2
    by_contra! h6
    nlinarith [sq_nonneg τ]
  -- the mean of the length is not small
  have hc2 : 1 / 2 ≤ c := by
    have hc0 : 0 ≤ c := by
      rw [hc, average_eq]
      exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (integral_nonneg fun x => hτ.le.trans (h x).1)
    have h4 : T.volume.real univ ≤ ∫ x, (2 * (v x - c) ^ 2 + 2 * c ^ 2) ∂T.volume := by
      rw [← h1]
      refine integral_mono (hi hf.contMDiff_norm_sq.continuous)
        (hi ((continuous_const.mul hvc).add continuous_const)) fun x => ?_
      have h5 := (h x).2.1
      have h6 := sq_nonneg (v x - 2 * c)
      show ‖f x‖ ^ 2 ≤ 2 * (v x - c) ^ 2 + 2 * c ^ 2
      linarith [sq_nonneg τ]
    rw [integral_add ((hi hvc).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul] at h4
    by_contra! h5
    have h6 : c ^ 2 ≤ 1 / 4 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 hvol.le
    linarith
  refine ⟨g, hg, fun x => (sq_le_one_iff₀ (norm_nonneg _)).1 (hg1 x), ?_, ?_⟩
  · have h4 : ∫ x, (1 - ‖g x‖ ^ 2) ∂T.volume ≤
        ∫ x, (16 * τ ^ 2 + 16 * (v x - c) ^ 2) ∂T.volume := by
      refine integral_mono (hi (continuous_const.sub hg.contMDiff_norm_sq.continuous))
        (hi (continuous_const.add (continuous_const.mul hvc))) fun x => ?_
      have h5 := (h x).2.2.1
      have h6 := hg1 x
      have h7 := sq_nonneg ‖g x‖
      show 1 - ‖g x‖ ^ 2 ≤ 16 * τ ^ 2 + 16 * (v x - c) ^ 2
      rcases le_total (1 / 4) (v x) with h8 | h8
      · nlinarith [sq_nonneg (v x - c), mul_nonneg (sub_nonneg.2 h6)
          (sub_nonneg.2 (pow_le_pow_left₀ (by norm_num) h8 2))]
      · nlinarith [sq_nonneg τ]
    rw [integral_add (integrable_const _) ((hi hvc).const_mul _), integral_const,
      integral_const_mul, smul_eq_mul] at h4
    linarith
  · rw [← integral_const_mul]
    refine integral_mono (hi hg') ((hi hf').const_mul _) fun x => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x).2.2.2.2 2

end FurtherProofs.InstantonKnot
