/-
Coclosed forms over an orbifold which are exact off a thin set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Integral
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinCutoff

/-!
# Coclosed forms off a thin set

Let a one-form on a closed orbifold, with values in a bundle, have no covariant divergence, and let
it be the covariant derivative of a section off a thin set.  The section may be unbounded, but its
product with a function of its length is bounded, and the form is positive against the covariant
derivative of the product.  So the form vanishes.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_damping`: the product with a function of the length.
* `FurtherProofs.Orbifold.MetricBundle.eq_zero_of_isThin`: the form vanishes.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace Topology
open Set MeasureTheory Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace
open InstantonKnot (IsThin)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- **The damping of a section**: its product with a positive function is bounded, and the covariant
derivative of the product is positive against that of the section. -/
theorem exists_damping (f : X → V) : ∃ r : X → ℝ, (∀ x, 0 < r x) ∧
    (∀ x, ‖r x • f x‖ ≤ 1) ∧ ∀ x, F.IsSmoothAt f x → IsSmoothFunctionAt I r x ∧
      r x ^ 3 * ‖F.gradient f x‖ ^ 2 ≤ ⟪F.gradient (fun y => r y • f y) x, F.gradient f x⟫ := by
  set θ : ℝ → ℝ := fun s => (√(1 + s))⁻¹
  set r : X → ℝ := fun y => θ ⟪f y, f y⟫
  have hp (x : X) : 0 < 1 + ⟪f x, f x⟫ := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  have hr0 (x : X) : 0 < r x := inv_pos.2 (Real.sqrt_pos.2 (hp x))
  have hr1 (x : X) : r x ^ 2 * (1 + ‖f x‖ ^ 2) = 1 := by
    rw [← real_inner_self_eq_norm_sq, inv_pow, Real.sq_sqrt (hp x).le, inv_mul_cancel₀ (hp x).ne']
  refine ⟨r, hr0, fun x => ?_, fun x hf => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (hr0 x).le]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, one_pow, ← hr1 x]
    nlinarith [sq_nonneg (r x)]
  have hm : IsSmoothFunctionAt I (fun y => ⟪f y, f y⟫) x :=
    isSmoothAt_trivial.1 (F.isParallelPairing_inner.isSmoothAt hf hf)
  have hθ (y : X) : ContDiffAt ℝ ∞ θ ⟪f y, f y⟫ :=
    ((contDiffAt_const.add contDiffAt_id).sqrt (hp y).ne').inv (Real.sqrt_pos.2 (hp y)).ne'
  have hrs : IsSmoothFunctionAt I r x :=
    ContMDiffAt.comp (g := θ) (lift x : Cover I X) (hθ _).contMDiffAt hm
  have hrd (i : Fin n) : T.frameDeriv i r x = -(r x ^ 3 * ⟪f x, F.deriv i f x⟫) := by
    have h1 : HasDerivAt θ (-(r x ^ 3 / 2)) ⟪f x, f x⟫ := by
      refine ((((hasDerivAt_id _).const_add 1).sqrt (hp x).ne').fun_inv
        (Real.sqrt_pos.2 (hp x)).ne').congr_deriv ?_
      simp only [r, θ]
      field_simp
    refine (T.frameDeriv_comp_real i h1.differentiableAt
      hm.isDiffFunctionAt).trans ?_
    rw [h1.deriv, frameDeriv_inner hf.isDiffAt hf.isDiffAt, real_inner_comm (f x)]
    ring
  refine ⟨hrs, ?_⟩
  have h1 (i : Fin n) : r x ^ 3 * ‖F.deriv i f x‖ ^ 2 ≤
      ⟪F.deriv i (fun y => r y • f y) x, F.deriv i f x⟫ := by
    rw [deriv_smul hrs.isDiffFunctionAt hf.isDiffAt,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, hrd, real_inner_self_eq_norm_sq]
    have h2 := real_inner_mul_inner_self_le (f x) (F.deriv i f x)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
    have h3 : r x = r x ^ 3 * (1 + ‖f x‖ ^ 2) := by linear_combination -r x * hr1 x
    have h4 := mul_le_mul_of_nonneg_left h2 (pow_pos (hr0 x) 3).le
    linear_combination h4 - ‖F.deriv i f x‖ ^ 2 * h3
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h1 i

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space X] [CompactSpace X]
  {S : Set X}

/-- **Coclosed forms which are exact off a thin set vanish.** -/
theorem eq_zero_of_isThin (hS : IsThin T.cover (proj ⁻¹' S)) {a : X → PiLp 2 fun _ : Fin n => V}
    (ha : F.forms.IsSmooth a) (h0 : ∀ x, F.divergence a x = 0) {f : X → V}
    (hf : ∀ x ∉ S, F.IsSmoothAt f x) (hd : ∀ x ∉ S, F.gradient f x = a x) : a = 0 := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨r, hr0, hr1, hr⟩ := F.exists_damping f
  obtain ⟨B, hB⟩ := (isCompact_range ha.continuous_norm).bddAbove
  replace hB (x : X) : ‖a x‖ ≤ B := hB ⟨x, rfl⟩
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀)
  obtain ⟨z, hz, hzS⟩ := hS.dense_compl.inter_open_nonempty {y | 0 < ‖a (proj y)‖}
    (isOpen_lt continuous_const (ha.continuous_norm.comp continuous_proj))
    ⟨lift x₀, norm_pos_iff.2 (by rwa [proj_lift])⟩
  obtain ⟨x, hx, hxS⟩ : ∃ x, 0 < ‖a x‖ ∧ x ∉ S := ⟨_, hz, hzS⟩
  set g : X → ℝ := fun y => r y ^ 3 * ‖a y‖ ^ 2
  have hg : ContinuousAt (g ∘ proj) (lift x) := ((hr x (hf x hxS)).1.continuousAt.pow 3).mul
    ((ha.continuous_norm.comp continuous_proj).continuousAt.pow 2)
  have hg0 (y : X) : 0 ≤ g y := mul_nonneg (pow_pos (hr0 y) 3).le (sq_nonneg _)
  have hgx : 0 < g x := mul_pos (pow_pos (hr0 x) 3) (pow_pos hx 2)
  set c := g x / 2
  have hc : 0 < c := half_pos hgx
  obtain ⟨W, hWc, hW, hxW⟩ := mem_nhds_iff.1 (hg.eventually (lt_mem_nhds (a := c)
    (by rw [Function.comp_apply, proj_lift]; exact half_lt_self hgx)))
  replace hWc : ∀ y ∈ proj '' W, c < g y := forall_mem_image.2 hWc
  replace hW : IsOpen (proj '' W) := isOpenMap_proj _ hW
  obtain ⟨C, hC⟩ := MetricFrame.exists_cutoff_of_isThin hS (isClosed_of_isThin hS).isCompact
  have key (δ : ℝ≥0∞) (hδ : 0 < δ) : ENNReal.ofReal c * T.volume (proj '' W) ≤
      (ENNReal.ofReal c + ENNReal.ofReal B * (n * NNReal.sqrt C)) * δ := by
    obtain ⟨η, hη, h01, hη0, hη1, hηd⟩ := hC (min δ (δ ^ 2)) (lt_min hδ (ENNReal.pow_pos hδ 2))
    have hs : F.IsSmooth fun y => η y • r y • f y := by
      refine isSmooth_iff.2 fun x => ?_
      by_cases hx : x ∈ S
      · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
        filter_upwards [nhds_le_nhdsSet hx hη0] with y hy
        rw [hy, zero_smul, Pi.zero_apply]
      · exact .smul (hη.isSmoothFunctionAt x) (.smul (hr x (hf x hx)).1 (hf x hx))
    set P : X → ℝ := fun y => ⟪F.gradient (fun y => η y • r y • f y) y, a y⟫
    have hP : Integrable P T.volume := ((MetricBundle.isSmooth_gradient hs).contMDiff_inner
      ha).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hP0 : ∫ y, P y ∂T.volume = 0 := by
      have h := F.integral_inner_divergence hs ha (.inl (.of_compactSpace _))
      simp only [h0, inner_zero_right, integral_zero] at h
      exact neg_eq_zero.1 h.symm
    set K := tsupport fun y => 1 - η y
    have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
    have hD (i : Fin n) : MemLp (T.frameDeriv i η) 2 T.volume :=
      funext (deriv_trivial (T := T) i η) ▸
        (isSmooth_trivial (T := T).2 hη).memLp_deriv 2 (.of_compactSpace _) i
    have hD1 (i : Fin n) : Integrable (T.frameDeriv i η) T.volume := (hD i).integrable one_le_two
    have hDδ (i : Fin n) : ∫⁻ y, ‖T.frameDeriv i η y‖ₑ ∂T.volume ≤ NNReal.sqrt C * δ := by
      have h1 : eLpNorm (T.frameDeriv i η) 2 T.volume ≤ NNReal.sqrt C := by
        refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
        rw [InstantonKnot.eLpNorm_two_sq, ← ENNReal.coe_pow, NNReal.sq_sqrt]
        exact hηd i
      have h2 : K.indicator (T.frameDeriv i η) = T.frameDeriv i η := by
        refine indicator_eq_self.2 (Function.support_subset_iff'.2 fun y hy => ?_)
        rw [T.frameDeriv_congr i (g := fun _ => 1) ((notMem_tsupport_iff_eventuallyEq.1 hy).mono
          fun z hz => (sub_eq_zero.1 hz).symm), T.frameDeriv_fun_const]
      rw [← eLpNorm_one_eq_lintegral_enorm, ← h2, eLpNorm_indicator_eq_eLpNorm_restrict hK]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        (hD i).aestronglyMeasurable.restrict).trans (mul_le_mul'
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h1) ?_)
      rw [Measure.restrict_apply_univ]
      refine (ENNReal.rpow_le_rpow (hη1.trans (min_le_right _ _)) (by norm_num)).trans_eq ?_
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    set D : X → ℝ := fun y => ∑ i, ‖T.frameDeriv i η y‖
    have hle (y : X) : η y * g y ≤ P y + B * D y := by
      by_cases hy : y ∈ S
      · have h1 : F.gradient (fun y => η y • r y • f y) y = 0 := by
          refine gradient_eq_zero_of_notMem_tsupport (notMem_tsupport_iff_eventuallyEq.2 ?_)
          filter_upwards [nhds_le_nhdsSet hy hη0] with z hz
          rw [hz, zero_smul, Pi.zero_apply]
        simp only [P, h1, inner_zero_left, zero_add, hη0.self_of_nhdsSet y hy, zero_mul]
        positivity
      · obtain ⟨h1, h2⟩ := hr y (hf y hy)
        have h3 (i : Fin n) : η y * ⟪F.deriv i (fun y => r y • f y) y, a y i⟫ -
            B * ‖T.frameDeriv i η y‖ ≤ ⟪F.deriv i (fun y => η y • r y • f y) y, a y i⟫ := by
          rw [deriv_smul (hη.isDiffFunctionAt y) (IsSmoothAt.smul h1 (hf y hy)).isDiffAt,
            inner_add_left, real_inner_smul_left (r y • f y), real_inner_smul_left (F.deriv i _ y)]
          have h4 : |⟪r y • f y, a y i⟫| ≤ B := (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul (hr1 y) ((PiLp.norm_apply_le _ i).trans (hB y)) (norm_nonneg _)
              zero_le_one).trans_eq (one_mul B))
          have h5 := neg_abs_le (T.frameDeriv i η y * ⟪r y • f y, a y i⟫)
          rw [abs_mul, ← Real.norm_eq_abs (T.frameDeriv i η y)] at h5
          have h6 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (T.frameDeriv i η y))
          linarith
        have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
        rw [hd y hy, PiLp.inner_apply] at h2
        have h5 := (mul_le_mul_of_nonneg_left h2 (h01 y).1).trans (sub_le_iff_le_add.1 h4)
        exact h5.trans_eq (congrArg (· + _) (PiLp.inner_apply (F.gradient _ y) (a y)).symm)
    have hi : Integrable (fun y => P y + B * D y) T.volume :=
      hP.add ((integrable_finsetSum _ fun i (_ : i ∈ Finset.univ) => (hD1 i).norm).const_mul B)
    have hi0 : ∫ y, P y + B * D y ∂T.volume = B * ∑ i, ∫ y, ‖T.frameDeriv i η y‖ ∂T.volume := by
      rw [integral_add hP ((integrable_finsetSum _ fun i _ => (hD1 i).norm).const_mul B), hP0,
        zero_add, integral_const_mul, integral_finsetSum _ fun i _ => (hD1 i).norm]
    have h1 (y : X) : (proj '' W).indicator (fun _ => ENNReal.ofReal c) y ≤
        K.indicator (fun _ => ENNReal.ofReal c) y + ENNReal.ofReal (P y + B * D y) := by
      refine indicator_apply_le' (fun hy => ?_) fun _ => zero_le
      by_cases hyK : y ∈ K
      · rw [indicator_of_mem hyK]
        exact le_self_add
      · have h2 : 1 - η y = 0 := (notMem_tsupport_iff_eventuallyEq.1 hyK).self_of_nhds
        have h3 := hle y
        rw [← sub_eq_zero.1 h2, one_mul] at h3
        exact (ENNReal.ofReal_le_ofReal ((hWc y hy).le.trans h3)).trans le_add_self
    have h2 := lintegral_mono (μ := T.volume) h1
    rw [lintegral_indicator_const hW.measurableSet,
      lintegral_add_left (measurable_const.indicator hK), lintegral_indicator_const hK,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun y => (mul_nonneg (h01 y).1 (hg0 y)).trans (hle y)), hi0,
      ENNReal.ofReal_mul hB0, ENNReal.ofReal_sum_of_nonneg
        fun i _ => integral_nonneg fun y => norm_nonneg _] at h2
    rw [add_mul, mul_assoc, mul_assoc]
    refine h2.trans (add_le_add (mul_le_mul' le_rfl (hη1.trans (min_le_left _ _)))
      (mul_le_mul' le_rfl ?_))
    refine (Finset.sum_le_card_nsmul _ _ (NNReal.sqrt C * δ) fun i _ => ?_).trans_eq (by simp)
    exact (ofReal_integral_norm_eq_lintegral_enorm (hD1 i)).trans_le (hDδ i)
  have h := ge_of_tendsto' (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
    (.inr (by finiteness))) fun k => key _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  rw [mul_zero, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at h
  exact h.elim hc.not_ge (hW.measure_ne_zero T.volume ⟨x, lift x, hxW, proj_lift x⟩)

end FurtherProofs.Orbifold.MetricBundle
