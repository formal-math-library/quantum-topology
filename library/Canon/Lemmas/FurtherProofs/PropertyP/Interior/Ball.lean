/-
A bound for the value at the centre of a ball, for operators of Dirac type with variable
coefficients.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Fields
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The value at the centre of a ball

Let `D v = ∑ j, γ j (X j v)` be an operator of Dirac type on Euclidean four-space whose vector
fields `X j` are linearly independent at `x` and have bounded derivatives.  On small balls of radius
`r` about `x` the value `v x` is at most a constant times
`r sup ‖D v‖ + r sup ‖v‖ + r⁻⁴ ∫ ‖v‖`.

## Main result

* `FurtherProofs.PropertyP.IsDiracSymbol.exists_norm_centre_le`.
-/

open MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}

/-- The integral of the kernel over a ball. -/
theorem setLIntegral_enorm_rpow_neg_three {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 4)) r, ‖y‖ₑ ^ (-3 : ℝ) =
      ENNReal.ofReal (4 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) * r) := by
  have hpow : ∀ y ∈ Ioo (0 : ℝ) r, y ^ (4 - 1) • (y ^ 3)⁻¹ = 1 := fun y hy => by
    have := hy.1.ne'
    rw [smul_eq_mul]
    field_simp
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 4) => (‖y‖ ^ 3)⁻¹) (ball 0 r) := by
    refine (integrableOn_fun_norm_addHaar (μ := volume) (f := fun y => (y ^ 3)⁻¹)).2 ?_
    rw [finrank_euclideanSpace_fin]
    exact (integrableOn_congr_fun hpow measurableSet_Ioo).2 (integrableOn_const (by simp))
  have h2 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin 4)) r, (‖y‖ ^ 3)⁻¹ =
      4 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) * r := by
    have h3 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 4)))
      ((Iio r).indicator fun y : ℝ => (y ^ 3)⁻¹)
    have h4 : (fun x : EuclideanSpace ℝ (Fin 4) => (Iio r).indicator (fun y : ℝ => (y ^ 3)⁻¹) ‖x‖) =
        (ball 0 r).indicator fun x => (‖x‖ ^ 3)⁻¹ := by
      ext x
      simp [indicator]
    have h5 : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • (Iio r).indicator (fun y : ℝ => (y ^ 3)⁻¹) y =
        r := by
      have h6 : ∀ y ∈ Ioi (0 : ℝ), y ^ (4 - 1) • (Iio r).indicator (fun y : ℝ => (y ^ 3)⁻¹) y =
          (Iio r).indicator 1 y := fun y hy => by
        by_cases hyr : y ∈ Iio r
        · rw [indicator_of_mem hyr, indicator_of_mem hyr, hpow y ⟨hy, hyr⟩, Pi.one_apply]
        · rw [indicator_of_notMem hyr, indicator_of_notMem hyr, smul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi h6, setIntegral_indicator measurableSet_Iio,
        Ioi_inter_Iio]
      simp [hr.le]
    rw [h4, integral_indicator measurableSet_ball, finrank_euclideanSpace_fin, h5] at h3
    rw [h3, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [← h2, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun y => by positivity)]
  refine lintegral_congr_ae ?_
  have h0 : ∀ᵐ y : EuclideanSpace ℝ (Fin 4) ∂volume.restrict (ball 0 r), y ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [h0] with y hy
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy), Real.rpow_neg (norm_nonneg _)]
  norm_cast

/-- A cut-off function on a ball. -/
theorem exists_cutoff_ball : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
    ∃ χ : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ 1 χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ ball 0 (r / 2), χ y = 1) ∧ tsupport χ ⊆ ball 0 r ∧ HasCompactSupport χ ∧
      ∀ y, ‖fderiv ℝ χ y‖ ≤ c / r := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨c, hc⟩ := (hχ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  refine ⟨max c 1, by positivity, fun r hr => ⟨fun y => χ (r⁻¹ • y),
    hχ.comp (contDiff_const_smul _), fun y => ⟨χ.nonneg, χ.le_one⟩, fun y hy => ?_, ?_, ?_,
    fun y => ?_⟩⟩
  · refine χ.one_of_mem_closedBall ?_
    rw [mem_ball_zero_iff] at hy
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_le_iff₀ hr]
    show ‖y‖ ≤ r * (1 / 2)
    linarith
  · have h1 : tsupport (fun y => χ (r⁻¹ • y)) ⊆ closedBall 0 (3 / 4 * r) := by
      refine closure_minimal (fun y hy => ?_) isClosed_closedBall
      have h2 : r⁻¹ • y ∈ Function.support χ := hy
      rw [χ.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_lt_iff₀ hr] at h2
      rw [mem_closedBall_zero_iff, mul_comm]
      exact h2.le
    refine h1.trans (closedBall_subset_ball (by linarith))
  · exact χ.hasCompactSupport.comp_smul (inv_ne_zero hr.ne')
  · have h1 : HasFDerivAt (fun y => χ (r⁻¹ • y))
        (fderiv ℝ χ (r⁻¹ • y) ∘L (r⁻¹ • ContinuousLinearMap.id ℝ _)) y :=
      ((hχ.differentiable one_ne_zero) _).hasFDerivAt.comp y
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.const_smul r⁻¹)
    rw [h1.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, inv_mul_eq_div]
    gcongr
    exact (hc _).trans (le_max_left _ _)

/-- The bound at the origin for fields which are the coordinate fields there. -/
private theorem exists_norm_zero_le (h : IsDiracSymbol γ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (Λ : ℝ≥0)
      (v : EuclideanSpace ℝ (Fin 4) → V) (r : ℝ), 0 < r → r ≤ 1 → (∀ j, ContDiff ℝ 1 (X j)) →
      ContDiff ℝ 1 v →
      (∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r,
        ‖X j y - EuclideanSpace.single j 1‖ ≤ Λ * ‖y‖ ∧ ‖fderiv ℝ (X j) y‖ ≤ Λ) →
      ∀ m f : ℝ, 0 ≤ m → 0 ≤ f → (∀ y ∈ ball 0 r, ‖v y‖ ≤ m) →
      (∀ y ∈ ball 0 r, ‖∑ j, γ j (fderiv ℝ v y (X j y))‖ ≤ f) →
      ‖v 0‖ ≤ C * (1 + Λ) * (r * (f + m) + (r ^ 4)⁻¹ * ∫ y in ball 0 r, ‖v y‖) := by
  obtain ⟨C, hC⟩ := h.exists_enorm_zero_le_of_fields
  obtain ⟨c, hc, hcut⟩ := exists_cutoff_ball
  set κ : ℝ := 4 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hκ : 0 ≤ κ := by positivity
  refine ⟨C * κ + 32 * c * C + 1, by positivity,
    fun X Λ v r hr hr1 hX hv hXΛ m f hm hf hvm hvf => ?_⟩
  obtain ⟨χ, hχ, h01, h1, hsupp, hcs, hχ'⟩ := hcut r hr
  have hΛ : 0 ≤ (Λ : ℝ) := Λ.2
  set w : EuclideanSpace ℝ (Fin 4) → V := fun y => χ y • v y
  have hw : ContDiff ℝ 1 w := hχ.smul hv
  have hws : tsupport w ⊆ tsupport χ := closure_mono (Function.support_smul_subset_left χ v)
  have hwc : HasCompactSupport w := hcs.smul_right
  have hw' (y X) : fderiv ℝ w y X = χ y • fderiv ℝ v y X + fderiv ℝ χ y X • v y := by
    have h2 : HasFDerivAt w _ y := ((hχ.differentiable one_ne_zero) y).hasFDerivAt.smul
      ((hv.differentiable one_ne_zero) y).hasFDerivAt
    rw [h2.fderiv]
    simp
  have h0 : w 0 = v 0 := by
    show χ 0 • v 0 = v 0
    rw [h1 0 (by simp [hr]), one_smul]
  have key := hC X Λ w hX hw hwc (fun j y hy => (hXΛ j y (hsupp (hws hy))).1)
    fun j y hy => (hXΛ j y (hsupp (hws hy))).2
  have hptw (y : EuclideanSpace ℝ (Fin 4)) : ‖y‖ₑ ^ (-3 : ℝ) *
      (‖∑ j, γ j (fderiv ℝ w y (X j y))‖ₑ + Λ * ‖w y‖ₑ) ≤
      (ball 0 r).indicator (fun y => ‖y‖ₑ ^ (-3 : ℝ) * ENNReal.ofReal (f + Λ * m) +
        ENNReal.ofReal (32 * c * (1 + Λ) * (r ^ 4)⁻¹) * ‖v y‖ₑ) y := by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r
    · rw [indicator_of_mem hy]
      have hyr := mem_ball_zero_iff.1 hy
      set g : ℝ := ∑ j, |fderiv ℝ χ y (X j y)| * ‖v y‖
      have hg : 0 ≤ g := by positivity
      have hD : ‖∑ j, γ j (fderiv ℝ w y (X j y))‖ ≤ f + g := by
        have h2 : ∑ j, γ j (fderiv ℝ w y (X j y)) = χ y • ∑ j, γ j (fderiv ℝ v y (X j y)) +
            ∑ j, fderiv ℝ χ y (X j y) • γ j (v y) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [hw', map_add, map_smul, map_smul]
        rw [h2]
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (le_of_eq ?_)))
        · rw [norm_smul, Real.norm_of_nonneg (h01 y).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (h01 y).2).trans (hvf y hy)
        · exact Finset.sum_congr rfl fun j _ => by rw [norm_smul, h.norm_map, Real.norm_eq_abs]
      have hwm : ‖w y‖ ≤ m := by
        show ‖χ y • v y‖ ≤ m
        rw [norm_smul, Real.norm_of_nonneg (h01 y).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (h01 y).2).trans (hvm y hy)
      have h3 : ‖∑ j, γ j (fderiv ℝ w y (X j y))‖ₑ + Λ * ‖w y‖ₑ ≤
          ENNReal.ofReal (f + Λ * m) + ENNReal.ofReal g := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul hΛ, ← ENNReal.ofReal_add (norm_nonneg _) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hg]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left hwm hΛ
        linarith
      refine (mul_le_mul' le_rfl h3).trans ?_
      rw [mul_add]
      refine add_le_add le_rfl ?_
      by_cases hy2 : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) (r / 2)
      · have h4 : fderiv ℝ χ y = 0 := by
          have h5 : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds hy2] with z hz using h1 z hz
          rw [h5.fderiv_eq, fderiv_fun_const]
          rfl
        have h6 : g = 0 := Finset.sum_eq_zero fun j _ => by simp [h4]
        rw [h6, ENNReal.ofReal_zero, mul_zero]
        exact zero_le
      · have hy3 : r / 2 ≤ ‖y‖ := by
          rw [mem_ball_zero_iff] at hy2
          exact not_lt.1 hy2
        have hy0 : 0 < ‖y‖ := by linarith
        have h7 (j) : |fderiv ℝ χ y (X j y)| ≤ c / r * (1 + Λ) := by
          rw [← Real.norm_eq_abs]
          refine ((fderiv ℝ χ y).le_opNorm _).trans (mul_le_mul (hχ' y) ?_ (norm_nonneg _)
            (by positivity))
          have h8 := (hXΛ j y hy).1
          have h9 := norm_sub_norm_le (X j y) (EuclideanSpace.single j (1 : ℝ))
          rw [PiLp.norm_single, norm_one] at h9
          nlinarith
        have h10 : g ≤ 4 * (c / r * (1 + Λ)) * ‖v y‖ := by
          refine (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (h7 j) (norm_nonneg _)).trans (le_of_eq ?_)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy0, ← ENNReal.ofReal_mul (by positivity),
          ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h11 : ‖y‖ ^ (-3 : ℝ) ≤ 8 / r ^ 3 := by
          rw [Real.rpow_neg hy0.le]
          norm_cast
          rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
          calc r ^ 3 / 8 = (r / 2) ^ 3 := by ring
            _ ≤ ‖y‖ ^ 3 := by gcongr
        calc ‖y‖ ^ (-3 : ℝ) * g ≤ 8 / r ^ 3 * (4 * (c / r * (1 + Λ)) * ‖v y‖) :=
              mul_le_mul h11 h10 hg (by positivity)
          _ = 32 * c * (1 + Λ) * (r ^ 4)⁻¹ * ‖v y‖ := by
              field_simp
              ring
    · rw [indicator_of_notMem hy]
      have hyw : y ∉ tsupport w := fun hyw => hy (hsupp (hws hyw))
      rw [image_eq_zero_of_notMem_tsupport hyw, fderiv_of_notMem_tsupport (𝕜 := ℝ) hyw]
      simp
  have hvi : IntegrableOn v (ball 0 r) :=
    (hv.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  set J : ℝ := ∫ y in ball (0 : EuclideanSpace ℝ (Fin 4)) r, ‖v y‖
  have hJ : 0 ≤ J := integral_nonneg fun y => norm_nonneg _
  have hfin : ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) * (‖∑ j, γ j (fderiv ℝ w y (X j y))‖ₑ + Λ * ‖w y‖ₑ) ≤
      ENNReal.ofReal (κ * r * (f + Λ * m) + 32 * c * (1 + Λ) * (r ^ 4)⁻¹ * J) := by
    refine (lintegral_mono hptw).trans (le_of_eq ?_)
    rw [lintegral_indicator measurableSet_ball, lintegral_add_right _
      (hv.continuous.enorm.measurable.const_mul _), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_enorm_rpow_neg_three hr,
      ← ofReal_integral_norm_eq_lintegral_enorm hvi, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hreal : ‖v 0‖ ≤ C * (κ * r * (f + Λ * m) + 32 * c * (1 + Λ) * (r ^ 4)⁻¹ * J) := by
    have h2 := key.trans (mul_le_mul' le_rfl hfin)
    rw [h0, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  refine hreal.trans ?_
  have hC : 0 ≤ (C : ℝ) := C.2
  have h3 : f + Λ * m ≤ (1 + Λ) * (f + m) := by nlinarith [mul_nonneg hΛ hf]
  have h4 : C * (κ * r * (f + Λ * m)) ≤ C * κ * (1 + Λ) * (r * (f + m)) := by
    calc C * (κ * r * (f + Λ * m)) ≤ C * (κ * r * ((1 + Λ) * (f + m))) := by gcongr
      _ = C * κ * (1 + Λ) * (r * (f + m)) := by ring
  have h5 : 0 ≤ (1 + Λ) * (r * (f + m)) := by positivity
  have h6 : 0 ≤ (1 + Λ) * ((r ^ 4)⁻¹ * J) := by positivity
  have h7 : 0 ≤ C * κ := by positivity
  have h8 : 0 ≤ 32 * c * C := by positivity
  calc _ = C * (κ * r * (f + Λ * m)) + 32 * c * C * ((1 + Λ) * ((r ^ 4)⁻¹ * J)) := by ring
    _ ≤ C * κ * (1 + Λ) * (r * (f + m)) + 32 * c * C * ((1 + Λ) * ((r ^ 4)⁻¹ * J)) := by gcongr
    _ ≤ (C * κ + 32 * c * C + 1) * (1 + Λ) * (r * (f + m) + (r ^ 4)⁻¹ * J) := by
        nlinarith [mul_nonneg h8 h5, mul_nonneg h7 h6]

/-- The determinant of a linear map which does not shrink vectors much. -/
private theorem pow_le_abs_det {L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)} {c : ℝ}
    (hc : 0 < c) (hL : ∀ y, c * ‖y‖ ≤ ‖L y‖) :
    c ^ 4 ≤ |(L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).det| := by
  have h1 : ball (0 : EuclideanSpace ℝ (Fin 4)) (c * 1) ⊆ L '' ball 0 1 := fun z hz => by
    refine ⟨L.symm z, ?_, L.apply_symm_apply z⟩
    have h2 := hL (L.symm z)
    rw [L.apply_symm_apply] at h2
    rw [mem_ball_zero_iff] at hz ⊢
    exact lt_of_mul_lt_mul_left (h2.trans_lt hz) hc.le
  have h2 := measure_mono (μ := volume) h1
  rw [Measure.addHaar_ball_mul_of_pos volume 0 hc, finrank_euclideanSpace_fin,
    ← ContinuousLinearEquiv.coe_coe, Measure.addHaar_image_continuousLinearMap] at h2
  have h3 : volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ 0 :=
    (measure_ball_pos _ _ one_pos).ne'
  have h4 := (ENNReal.mul_le_mul_iff_left h3 measure_ball_lt_top.ne).1 h2
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 h4

/-- The integral of the norm after a change of variables which does not shrink or stretch much. -/
theorem setIntegral_norm_add_apply_le {F : Type*} [NormedAddCommGroup F]
    {v : EuclideanSpace ℝ (Fin 4) → F} (hv : Continuous v)
    {L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)} {c : ℝ} (hc : 0 < c)
    (hL : ∀ y, c * ‖y‖ ≤ ‖L y‖ ∧ ‖L y‖ ≤ c⁻¹ * ‖y‖) (x : EuclideanSpace ℝ (Fin 4)) (r : ℝ) :
    ∫ y in ball 0 (c * r), ‖v (x + L y)‖ ≤ (c ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖ := by
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure
    (EuclideanSpace ℝ (Fin 4))) (s := ball 0 (c * r)) measurableSet_ball
    (fun y _ => (L.hasFDerivAt.const_add x).hasFDerivWithinAt)
    (fun y _ z _ hyz => L.injective (add_left_cancel hyz)) fun y => ‖v y‖
  have h3 : ∫ y in (fun y => x + L y) '' ball 0 (c * r), ‖v y‖ ≤ ∫ y in ball x r, ‖v y‖ := by
    refine setIntegral_mono_set
      ((hv.norm.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
        ball_subset_closedBall) (ae_of_all _ fun y => norm_nonneg _) (LE.le.eventuallyLE ?_)
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact (hL y).2.trans_lt ((inv_mul_lt_iff₀ hc).2 hy)
  rw [h2, integral_smul, smul_eq_mul] at h3
  rw [le_inv_mul_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (pow_le_abs_det hc fun y => (hL y).1)
    (integral_nonneg fun y => norm_nonneg _)).trans h3

/-- The linear map which carries the standard basis to the vectors `w j`. -/
theorem exists_equiv_apply_single {w : Fin 4 → EuclideanSpace ℝ (Fin 4)} {c : ℝ} (hc : 0 < c)
    (hw : ∀ y : EuclideanSpace ℝ (Fin 4), c * ‖y‖ ≤ ‖∑ j, y j • w j‖) :
    ∃ L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ j, L (EuclideanSpace.single j 1) = w j) ∧ ∀ y, L y = ∑ j, y j • w j := by
  let L₀ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun y := ∑ j, y j • w j
      map_add' y z := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' a y := by simp [mul_smul, Finset.smul_sum] }
  have hinj : Function.Injective L₀ := (injective_iff_map_eq_zero L₀).2 fun y hy => by
    have h1 := hw y
    rw [show ∑ j, y j • w j = 0 from hy, norm_zero] at h1
    exact norm_eq_zero.1 (le_antisymm (by nlinarith) (norm_nonneg y))
  refine ⟨(LinearEquiv.ofInjectiveEndo L₀ hinj).toContinuousLinearEquiv, fun j => ?_, fun y => rfl⟩
  show ∑ i, EuclideanSpace.single j (1 : ℝ) i • w i = w j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The bound at `x`, by the linear map which carries the coordinate fields to the fields at `x`. -/
private theorem exists_norm_centre_le_of_equiv (h : IsDiracSymbol γ) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) (Λ : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (v : EuclideanSpace ℝ (Fin 4) → V) (x : EuclideanSpace ℝ (Fin 4)) (r : ℝ)
      (L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)), 0 < r → r ≤ 1 →
      (∀ j, ContDiff ℝ 1 (X j)) → ContDiff ℝ 1 v → (∀ j, ∀ y ∈ ball x r, ‖fderiv ℝ (X j) y‖ ≤ Λ) →
      (∀ j, L (EuclideanSpace.single j 1) = X j x) → (∀ y, c * ‖y‖ ≤ ‖L y‖ ∧ ‖L y‖ ≤ c⁻¹ * ‖y‖) →
      ∀ m f : ℝ, 0 ≤ m → 0 ≤ f → (∀ y ∈ ball x r, ‖v y‖ ≤ m) →
      (∀ y ∈ ball x r, ‖∑ j, γ j (fderiv ℝ v y (X j y))‖ ≤ f) →
      ‖v x‖ ≤ C * (r * (f + m) + (r ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_zero_le h
  set Λ' : ℝ≥0 := ⟨c⁻¹ * Λ * c⁻¹, by positivity⟩
  refine ⟨C * (1 + Λ') * (c ^ 8)⁻¹, by positivity, fun X v x r L hr hr1 hX hv hΛ hLX hbd m f hm hf
    hvm hvf => ?_⟩
  have hsymm (w) : ‖L.symm w‖ ≤ c⁻¹ * ‖w‖ := by
    have h1 := (hbd (L.symm w)).1
    rw [L.apply_symm_apply] at h1
    rwa [le_inv_mul_iff₀ hc]
  let F (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := x + L y
  have hF (y) : HasFDerivAt F (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) y :=
    L.hasFDerivAt.const_add x
  have hFx (y) : ‖F y - x‖ ≤ c⁻¹ * ‖y‖ := by
    rw [add_sub_cancel_left]
    exact (hbd y).2
  have hFc : ContDiff ℝ 1 F := contDiff_const.add L.contDiff
  have hcr : 0 < c * r := by positivity
  have hmaps : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) (c * r), F y ∈ ball x r := fun y hy => by
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball_iff_norm]
    refine (hFx y).trans_lt ?_
    rwa [inv_mul_lt_iff₀ hc]
  have hv' (y) : fderiv ℝ (v ∘ F) y = fderiv ℝ v (F y) ∘L
      (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    (((hv.differentiable one_ne_zero) _).hasFDerivAt.comp y (hF y)).fderiv
  have hX' (j y) : fderiv ℝ (fun y => L.symm (X j (F y))) y =
      (L.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∘L fderiv ℝ (X j) (F y) ∘L
        (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    (L.symm.hasFDerivAt.comp y
      (((hX j).differentiable one_ne_zero _).hasFDerivAt.comp y (hF y))).fderiv
  have hint : ∫ y in ball (0 : EuclideanSpace ℝ (Fin 4)) (c * r), ‖(v ∘ F) y‖ ≤
      (c ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖ :=
    setIntegral_norm_add_apply_le hv.continuous hc hbd x r
  have hX0 (j) (y) (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) (c * r)) :
      ‖L.symm (X j (F y)) - EuclideanSpace.single j 1‖ ≤ Λ' * ‖y‖ := by
    have h2 : L.symm (X j (F y)) - EuclideanSpace.single j 1 = L.symm (X j (F y) - X j x) := by
      rw [map_sub, ← hLX, L.symm_apply_apply]
    have h3 := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := X j)
      (fun z _ => ((hX j).differentiable one_ne_zero) z) (fun z hz => hΛ j z hz)
      (mem_ball_self hr) (hmaps y hy)
    rw [h2]
    refine (hsymm _).trans ?_
    calc c⁻¹ * ‖X j (F y) - X j x‖ ≤ c⁻¹ * (Λ * (c⁻¹ * ‖y‖)) := by
          gcongr
          exact h3.trans (mul_le_mul_of_nonneg_left (hFx y) (NNReal.coe_nonneg _))
      _ = Λ' * ‖y‖ := by
          show _ = c⁻¹ * Λ * c⁻¹ * ‖y‖
          ring
  have hX1 (j) (y) (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) (c * r)) :
      ‖fderiv ℝ (fun y => L.symm (X j (F y))) y‖ ≤ Λ' := by
    rw [hX']
    refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun w => ?_
    refine (hsymm _).trans ?_
    show _ ≤ c⁻¹ * Λ * c⁻¹ * ‖w‖
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact ((fderiv ℝ (X j) (F y)).le_opNorm (L w)).trans (mul_le_mul (hΛ j _ (hmaps y hy)) (hbd w).2
      (norm_nonneg _) (NNReal.coe_nonneg _))
  have key := hC (fun j y => L.symm (X j (F y))) Λ' (v ∘ F) (c * r) hcr (by nlinarith)
    (fun j => L.symm.contDiff.comp ((hX j).comp hFc)) (hv.comp hFc)
    (fun j y hy => ⟨hX0 j y hy, hX1 j y hy⟩) m f hm hf (fun y hy => hvm _ (hmaps y hy))
    fun y hy => by
      have h1 : ∑ j, γ j (fderiv ℝ (v ∘ F) y (L.symm (X j (F y)))) =
          ∑ j, γ j (fderiv ℝ v (F y) (X j (F y))) := Finset.sum_congr rfl fun j _ => by
        rw [hv', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply]
      rw [h1]
      exact hvf _ (hmaps y hy)
  have h4 : ‖(v ∘ F) 0‖ = ‖v x‖ := by simp [F]
  rw [h4] at key
  refine key.trans ?_
  have h5 : 0 ≤ ∫ y in ball x r, ‖v y‖ := integral_nonneg fun y => norm_nonneg _
  have h6 : c * r ≤ (c ^ 8)⁻¹ * r := by
    have : 1 ≤ (c ^ 8)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hc.le hc1)
    nlinarith
  have h7 : ((c * r) ^ 4)⁻¹ * ((c ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖) =
      (c ^ 8)⁻¹ * ((r ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖) := by
    field_simp
  rw [mul_assoc (C * (1 + Λ'))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_right h6 (by positivity))
    (mul_le_mul_of_nonneg_left hint (by positivity))).trans (le_of_eq ?_)
  rw [h7]
  ring

/-- **The value at the centre of a ball.** -/
theorem IsDiracSymbol.exists_norm_centre_le (h : IsDiracSymbol γ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (Λ : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (v : EuclideanSpace ℝ (Fin 4) → V) (x : EuclideanSpace ℝ (Fin 4)) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ j, ContDiff ℝ 1 (X j)) → ContDiff ℝ 1 v → (∀ j, ∀ y ∈ ball x r, ‖fderiv ℝ (X j) y‖ ≤ Λ) →
      (∀ y : EuclideanSpace ℝ (Fin 4), c * ‖y‖ ≤ ‖∑ j, y j • X j x‖ ∧
        ‖∑ j, y j • X j x‖ ≤ c⁻¹ * ‖y‖) →
      ∀ m f : ℝ, 0 ≤ m → 0 ≤ f → (∀ y ∈ ball x r, ‖v y‖ ≤ m) →
      (∀ y ∈ ball x r, ‖∑ j, γ j (fderiv ℝ v y (X j y))‖ ≤ f) →
      ‖v x‖ ≤ C * (r * (f + m) + (r ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_centre_le_of_equiv h hc hc1 Λ
  refine ⟨C, hC0, fun X v x r hr hr1 hX hv hΛ hbd => ?_⟩
  obtain ⟨L, hLX, hL⟩ := exists_equiv_apply_single hc fun y => (hbd y).1
  exact hC X v x r L hr hr1 hX hv hΛ hLX fun y => hL y ▸ hbd y

end FurtherProofs.PropertyP
