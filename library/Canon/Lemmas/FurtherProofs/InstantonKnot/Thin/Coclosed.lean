/-
Coclosed forms which are exact off a thin set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic

/-!
# Coclosed forms off a thin set

Let a one-form on a closed Riemannian manifold, with values in a bundle, have no covariant
divergence, and let it be the covariant derivative of a section off a thin set.  The section may be
unbounded, but its product with a function of its length is bounded, and the form is positive
against the covariant derivative of the product.  So the form vanishes.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_damping`: the function.
* `FurtherProofs.InstantonKnot.IsThin.eq_zero_of_gradient_eq`: the form vanishes.
-/

open Set MeasureTheory Manifold Filter Topology
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- **The damping of a section**: its product with a positive function is bounded, and the covariant
derivative of the product is positive against that of the section. -/
theorem MetricBundle.exists_damping (f : M → V) : ∃ r : M → ℝ, (∀ x, 0 < r x) ∧
    (∀ x, ‖r x • f x‖ ≤ 1) ∧ ∀ x, F.IsSmoothAt f x → ContMDiffAt I 𝓘(ℝ) ∞ r x ∧
      r x ^ 3 * ‖F.gradient f x‖ ^ 2 ≤ ⟪F.gradient (fun y => r y • f y) x, F.gradient f x⟫ := by
  set r : M → ℝ := fun y => (√(1 + ⟪f y, f y⟫))⁻¹
  have hp (x : M) : 0 < 1 + ⟪f x, f x⟫ := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  have hr0 (x : M) : 0 < r x := inv_pos.2 (Real.sqrt_pos.2 (hp x))
  have hr1 (x : M) : r x ^ 2 * (1 + ‖f x‖ ^ 2) = 1 := by
    rw [← real_inner_self_eq_norm_sq, inv_pow, Real.sq_sqrt (hp x).le, inv_mul_cancel₀ (hp x).ne']
  refine ⟨r, hr0, fun x => ?_, fun x hf => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (hr0 x).le]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, one_pow, ← hr1 x]
    nlinarith [sq_nonneg (r x)]
  have hm : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ⟪f y, f y⟫) x :=
    isSmoothAt_trivial.1 (F.isParallelPairing_inner.isSmoothAt hf hf)
  have hθ : ContDiffAt ℝ ∞ (fun s => (√(1 + s))⁻¹) ⟪f x, f x⟫ :=
    ((contDiffAt_const.add contDiffAt_id).sqrt (hp x).ne').inv (Real.sqrt_pos.2 (hp x)).ne'
  have hrs : ContMDiffAt I 𝓘(ℝ) ∞ r x :=
    ContMDiffAt.comp (g := fun s : ℝ => (√(1 + s))⁻¹) x hθ.contMDiffAt hm
  have hrd (i : Fin n) : frameDeriv T.frame i r x = -(r x ^ 3 * ⟪f x, F.deriv i f x⟫) := by
    have h1 : HasDerivAt (fun s : ℝ => (√(1 + s))⁻¹) (-(r x ^ 3 / 2)) ⟪f x, f x⟫ := by
      refine ((((hasDerivAt_id _).const_add 1).sqrt (hp x).ne').fun_inv
        (Real.sqrt_pos.2 (hp x)).ne').congr_deriv ?_
      simp only [r]
      field_simp
    have h2 := h1.hasFDerivAt.hasMFDerivAt.comp x (hm.mdifferentiableAt (by simp)).hasMFDerivAt
    refine (DFunLike.congr_fun h2.mfderiv (T.frame i x)).trans ?_
    show frameDeriv T.frame i (fun y => ⟪f y, f y⟫) x * -(r x ^ 3 / 2) = _
    rw [frameDeriv_inner hf.isDiffAt hf.isDiffAt, real_inner_comm (f x)]
    ring
  refine ⟨hrs, ?_⟩
  have h1 (i : Fin n) : r x ^ 3 * ‖F.deriv i f x‖ ^ 2 ≤
      ⟪F.deriv i (fun y => r y • f y) x, F.deriv i f x⟫ := by
    rw [deriv_smul (hrs.mdifferentiableAt (by simp)) hf.isDiffAt, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hrd, real_inner_self_eq_norm_sq]
    have h2 := real_inner_mul_inner_self_le (f x) (F.deriv i f x)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
    have h3 : r x = r x ^ 3 * (1 + ‖f x‖ ^ 2) := by linear_combination -r x * hr1 x
    have h4 := mul_le_mul_of_nonneg_left h2 (pow_pos (hr0 x) 3).le
    linear_combination h4 - ‖F.deriv i f x‖ ^ 2 * h3
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h1 i

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {S : Set M}

/-- **Coclosed forms which are exact off a thin set vanish.** -/
theorem IsThin.eq_zero_of_gradient_eq (hS : IsThin T S) {a : M → PiLp 2 fun _ : Fin n => V}
    (ha : F.forms.IsSmooth a) (h0 : ∀ x, F.divergence a x = 0) {f : M → V}
    (hf : ∀ x ∉ S, F.IsSmoothAt f x) (hd : ∀ x ∉ S, F.gradient f x = a x) : a = 0 := by
  obtain ⟨r, hr0, hr1, hr⟩ := F.exists_damping f
  obtain ⟨B, hB⟩ := (isCompact_range ha.continuous_norm).bddAbove
  replace hB (x : M) : ‖a x‖ ≤ B := hB ⟨x, rfl⟩
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀)
  obtain ⟨x, hx, hxS⟩ := hS.dense_compl.inter_open_nonempty {x | 0 < ‖a x‖}
    (isOpen_lt continuous_const ha.continuous_norm) ⟨x₀, norm_pos_iff.2 hx₀⟩
  set g : M → ℝ := fun y => r y ^ 3 * ‖a y‖ ^ 2
  have hg : ContinuousAt g x := ((hr x (hf x hxS)).1.continuousAt.pow 3).mul
    (ha.continuous_norm.continuousAt.pow 2)
  have hg0 (y : M) : 0 ≤ g y := mul_nonneg (pow_pos (hr0 y) 3).le (sq_nonneg _)
  set c := g x / 2
  have hc : 0 < c := half_pos (mul_pos (pow_pos (hr0 x) 3) (pow_pos hx 2))
  obtain ⟨W, hWc, hW, hxW⟩ := mem_nhds_iff.1 (hg.eventually (lt_mem_nhds (half_lt_self
    (mul_pos (pow_pos (hr0 x) 3) (pow_pos hx 2)))))
  have key (ε : ℝ≥0∞) (hε : 0 < ε) : ENNReal.ofReal c * T.volume W ≤
      (ENNReal.ofReal c + ENNReal.ofReal B * n) * ε := by
    obtain ⟨η, hη, h01, hη0, hη1, hηd⟩ := hS.exists_cutoff ε hε
    have hs : F.IsSmooth fun y => η y • r y • f y := MetricBundle.isSmooth_smul_of_eventually hη hη0
      fun x hx => .smul (hr x (hf x hx)).1 (hf x hx)
    set P : M → ℝ := fun y => ⟪F.gradient (fun y => η y • r y • f y) y, a y⟫
    have hP : Integrable P T.volume := ((MetricBundle.isSmooth_gradient hs).contMDiff_inner
      ha).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hP0 : ∫ y, P y ∂T.volume = 0 := by
      have h := F.integral_inner_divergence hs ha (.inl (.of_compactSpace _))
      simp only [h0, inner_zero_right, integral_zero] at h
      exact neg_eq_zero.1 h.symm
    have hD (i : Fin n) : Integrable (frameDeriv T.frame i η) T.volume := by
      have h := ((MetricBundle.isSmooth_trivial (T := T)).2 hη).memLp_deriv 1 (.of_compactSpace _) i
      rwa [funext (MetricBundle.deriv_trivial i η), memLp_one_iff_integrable] at h
    have hD' := (integrable_finsetSum _ fun i (_ : i ∈ Finset.univ) => (hD i).norm).const_mul B
    set D : M → ℝ := fun y => ∑ i, ‖frameDeriv T.frame i η y‖
    have hle (y : M) : η y * g y ≤ P y + B * D y := by
      by_cases hy : y ∈ S
      · have h1 : F.gradient (fun y => η y • r y • f y) y = 0 := by
          refine MetricBundle.gradient_eq_zero_of_notMem_tsupport
            (notMem_tsupport_iff_eventuallyEq.2 ?_)
          filter_upwards [nhds_le_nhdsSet hy hη0] with z hz
          rw [hz, zero_smul, Pi.zero_apply]
        simp only [P, h1, inner_zero_left, zero_add, hη0.self_of_nhdsSet y hy, zero_mul]
        positivity
      · obtain ⟨h1, h2⟩ := hr y (hf y hy)
        have h3 (i : Fin n) : η y * ⟪F.deriv i (fun y => r y • f y) y, a y i⟫ -
            B * ‖frameDeriv T.frame i η y‖ ≤ ⟪F.deriv i (fun y => η y • r y • f y) y, a y i⟫ := by
          rw [MetricBundle.deriv_smul (hη.mdifferentiableAt (by simp))
            (MetricBundle.IsSmoothAt.smul h1 (hf y hy)).isDiffAt, inner_add_left,
            real_inner_smul_left (r y • f y), real_inner_smul_left (F.deriv i _ y)]
          have h4 : |⟪r y • f y, a y i⟫| ≤ B := (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul (hr1 y) ((PiLp.norm_apply_le _ i).trans (hB y)) (norm_nonneg _)
              zero_le_one).trans_eq (one_mul B))
          have h5 := neg_abs_le (frameDeriv T.frame i η y * ⟪r y • f y, a y i⟫)
          rw [abs_mul, ← Real.norm_eq_abs (frameDeriv T.frame i η y)] at h5
          have h6 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (frameDeriv T.frame i η y))
          linarith
        have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
        rw [hd y hy, PiLp.inner_apply] at h2
        have h5 := (mul_le_mul_of_nonneg_left h2 (h01 y).1).trans (sub_le_iff_le_add.1 h4)
        exact h5.trans_eq (congrArg (· + _) (PiLp.inner_apply (F.gradient _ y) (a y)).symm)
    have hi : Integrable (fun y => P y + B * D y) T.volume := hP.add hD'
    have hi0 : ∫ y, P y + B * D y ∂T.volume =
        B * ∑ i, ∫ y, ‖frameDeriv T.frame i η y‖ ∂T.volume := by
      rw [integral_add hP hD', hP0, zero_add, integral_const_mul,
        integral_finsetSum _ fun i _ => (hD i).norm]
    have h1 (y : M) : W.indicator (fun _ => ENNReal.ofReal c) y ≤
        ENNReal.ofReal c * ‖1 - η y‖ₑ + ENNReal.ofReal (P y + B * D y) := by
      refine indicator_apply_le' (fun hy => ?_) fun _ => zero_le
      rw [← ofReal_norm, Real.norm_of_nonneg (sub_nonneg.2 (h01 y).2), ← ENNReal.ofReal_mul hc.le]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      have h2 : η y * c ≤ η y * g y := mul_le_mul_of_nonneg_left (le_of_lt (hWc hy)) (h01 y).1
      linarith [hle y]
    have hm : Measurable fun y => ENNReal.ofReal c * ‖1 - η y‖ₑ :=
      (continuous_const.sub hη.continuous).enorm.measurable.const_mul _
    have h2 := lintegral_mono (μ := T.volume) h1
    rw [lintegral_indicator_const hW.measurableSet, lintegral_add_left hm,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun y => (mul_nonneg (h01 y).1 (hg0 y)).trans (hle y)), hi0,
      ENNReal.ofReal_mul hB0, ENNReal.ofReal_sum_of_nonneg
        fun i _ => integral_nonneg fun y => norm_nonneg _] at h2
    refine h2.trans ?_
    rw [add_mul, mul_assoc]
    refine add_le_add (mul_le_mul' le_rfl hη1) (mul_le_mul' le_rfl ?_)
    refine (Finset.sum_le_card_nsmul _ _ ε fun i _ => ?_).trans_eq (by simp)
    exact (ofReal_integral_norm_eq_lintegral_enorm (hD i)).trans_le (hηd i)
  have h := ge_of_tendsto' (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
    (.inr (by finiteness))) fun k => key _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  rw [mul_zero, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at h
  exact h.elim hc.not_ge (hW.measure_ne_zero T.volume ⟨x, hxW⟩)

end FurtherProofs.InstantonKnot
