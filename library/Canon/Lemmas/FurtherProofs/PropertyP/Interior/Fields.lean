/-
The kernel inequality for operators of Dirac type with variable coefficients.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Kernel

/-!
# The kernel inequality for variable fields

Let `γ` be a symbol of Dirac type and `X j` vector fields on Euclidean four-space which at the
origin are the coordinate fields.  The kernel inequality at the origin holds for the operator
`D v = ∑ j, γ j (X j v)`, with an error of order zero: the difference of the two operators is
integrated by parts.

## Main result

* `FurtherProofs.PropertyP.IsDiracSymbol.exists_enorm_zero_le_of_fields`.
-/

open MeasureTheory Module Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}

/-- The derivative of a component of the smoothed kernel times a component of a small field. -/
private theorem enorm_deriv_le {δ : ℝ} (hδ : 0 < δ) {Λ : ℝ≥0} {y z z' : EuclideanSpace ℝ (Fin 4)}
    (hy : y ≠ 0) (hz : ‖z‖ ≤ Λ * ‖y‖) (hz' : ‖z'‖ ≤ Λ) (i j l : Fin 4) :
    ‖((if i = l then 1 else 0) / (‖y‖ ^ 2 + δ) ^ 2 - 4 * y i * y l / (‖y‖ ^ 2 + δ) ^ 3) * z j +
      y i / (‖y‖ ^ 2 + δ) ^ 2 * z' j‖ₑ ≤ 6 * Λ * ‖y‖ₑ ^ (-3 : ℝ) := by
  have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set r := ‖y‖
  have hq : 0 < r ^ 2 + δ := by positivity
  have hyi := PiLp.norm_apply_le y i
  have hyl := PiLp.norm_apply_le y l
  have hzj := (PiLp.norm_apply_le z j).trans hz
  have hzj' := (PiLp.norm_apply_le z' j).trans hz'
  rw [Real.norm_eq_abs] at hyi hyl hzj hzj'
  have h1 : |(if i = l then 1 else 0) / (r ^ 2 + δ) ^ 2 - 4 * y i * y l / (r ^ 2 + δ) ^ 3| ≤
      5 / (r ^ 2 + δ) ^ 2 := by
    have h2 : |4 * y i * y l / (r ^ 2 + δ) ^ 3| ≤ 4 / (r ^ 2 + δ) ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos hq 3), div_le_div_iff₀ (by positivity) (by positivity),
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h3 : |y i| * |y l| ≤ r ^ 2 + δ := by
        nlinarith [mul_le_mul hyi hyl (abs_nonneg _) h0.le]
      calc 4 * |y i| * |y l| * (r ^ 2 + δ) ^ 2 = 4 * (|y i| * |y l|) * (r ^ 2 + δ) ^ 2 := by ring
        _ ≤ 4 * (r ^ 2 + δ) * (r ^ 2 + δ) ^ 2 := by gcongr
        _ = 4 * (r ^ 2 + δ) ^ 3 := by ring
    have h4 : |((if i = l then 1 else 0) : ℝ) / (r ^ 2 + δ) ^ 2| ≤ 1 / (r ^ 2 + δ) ^ 2 := by
      split_ifs
      · rw [abs_of_pos (by positivity)]
      · simp
        positivity
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 1 / (r ^ 2 + δ) ^ 2 + 4 / (r ^ 2 + δ) ^ 2 := add_le_add h4 h2
      _ = 5 / (r ^ 2 + δ) ^ 2 := by ring
  have h5 : |y i / (r ^ 2 + δ) ^ 2| ≤ r / (r ^ 2 + δ) ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hq 2)]
    gcongr
  have h6 : r / (r ^ 2 + δ) ^ 2 ≤ r ^ (-3 : ℝ) := by
    rw [Real.rpow_neg h0.le, div_le_iff₀ (by positivity)]
    norm_cast
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_succ', pow_succ']
    calc r * r ^ 3 = (r ^ 2) ^ 2 := by ring
      _ ≤ (r ^ 2 + δ) ^ 2 := by gcongr; linarith
  have h7 : |((if i = l then 1 else 0) / (r ^ 2 + δ) ^ 2 - 4 * y i * y l / (r ^ 2 + δ) ^ 3) * z j +
      y i / (r ^ 2 + δ) ^ 2 * z' j| ≤ 6 * Λ * r ^ (-3 : ℝ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h8 := mul_le_mul h1 hzj (abs_nonneg _) (by positivity)
    have h9 := mul_le_mul h5 hzj' (abs_nonneg _) (by positivity)
    have h10 : 0 ≤ (Λ : ℝ) := Λ.2
    calc _ ≤ 5 / (r ^ 2 + δ) ^ 2 * (Λ * r) + r / (r ^ 2 + δ) ^ 2 * Λ := add_le_add h8 h9
      _ = 6 * Λ * (r / (r ^ 2 + δ) ^ 2) := by ring
      _ ≤ 6 * Λ * r ^ (-3 : ℝ) := by gcongr
  rw [Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal h7).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_coe_nnreal, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos h0]
  norm_num

/-- The smoothed kernel applied to the derivatives along small fields. -/
private theorem enorm_integral_fields_le (h : IsDiracSymbol γ) {δ : ℝ} (hδ : 0 < δ)
    {Z : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {Λ : ℝ≥0}
    (hZ : ∀ j, ContDiff ℝ 1 (Z j)) {v : EuclideanSpace ℝ (Fin 4) → V} (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) (hZ0 : ∀ j, ∀ y ∈ tsupport v, ‖Z j y‖ ≤ Λ * ‖y‖)
    (hZ1 : ∀ j, ∀ y ∈ tsupport v, ‖fderiv ℝ (Z j) y‖ ≤ Λ) :
    ‖∫ y : EuclideanSpace ℝ (Fin 4), ∑ i, (y i / (‖y‖ ^ 2 + δ) ^ 2) •
        ContinuousLinearMap.adjoint (γ i) (∑ j, γ j (fderiv ℝ v y (Z j y)))‖ₑ ≤
      384 * Λ * ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) * ‖v y‖ₑ := by
  have hq (y : EuclideanSpace ℝ (Fin 4)) : ‖y‖ ^ 2 + δ ≠ 0 := by positivity
  let k (i : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : ℝ := y i / (‖y‖ ^ 2 + δ) ^ 2
  let k' (i j : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
    (if i = j then 1 else 0) / (‖y‖ ^ 2 + δ) ^ 2 - 4 * y i * y j / (‖y‖ ^ 2 + δ) ^ 3
  let u (l : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : V := fderiv ℝ v y (EuclideanSpace.single l 1)
  let z' (j l : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
    fderiv ℝ (Z j) y (EuclideanSpace.single l 1)
  let a (i j l : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
    k' i l y * Z j y l + k i y * z' j l y l
  let T (i j : Fin 4) : V →L[ℝ] V := ContinuousLinearMap.adjoint (γ i) ∘L γ j
  have hT (i j) (p : V) : ‖T i j p‖ₑ = ‖p‖ₑ := by
    have h1 := h.adjoint.norm_map i (γ j p)
    rw [_root_.neg_apply, norm_neg, h.norm_map] at h1
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg _ h1
  have hk (i) : Continuous (k i) :=
    Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hq y)
  have hk' (i j) : Continuous (k' i j) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hq y)).sub
      (Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hq y))
  have hu (l) : Continuous (u l) := (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcu (l) : HasCompactSupport (u l) := hc.fderiv_apply ℝ _
  have hZc (j l) : Continuous fun y => Z j y l := by
    have := (hZ j).continuous
    fun_prop
  have hz' (j l) : Continuous fun y => z' j l y l := by
    have : Continuous (z' j l) := ((hZ j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    fun_prop
  have ha (i j l) : Continuous (a i j l) := ((hk' i l).mul (hZc j l)).add ((hk i).mul (hz' j l))
  have I1 (i j l) : Integrable fun y => (k i y * Z j y l) • u l y :=
    (((hk i).mul (hZc j l)).smul (hu l)).integrable_of_hasCompactSupport (hcu l).smul_left
  have I2 (i j l) : Integrable fun y => a i j l y • v y :=
    ((ha i j l).smul hv.continuous).integrable_of_hasCompactSupport hc.smul_left
  have key (i j l) : ∫ y, (k i y * Z j y l) • u l y = -∫ y, a i j l y • v y := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (I2 i j l) (I1 i j l)
      ((((hk i).mul (hZc j l)).smul hv.continuous).integrable_of_hasCompactSupport hc.smul_left)
      (fun y _ => ?_) fun y _ => ((hv.differentiable one_ne_zero) y).hasFDerivAt.hasLineDerivAt _
    have h1 := hasLineDerivAt_kernel hδ i l y
    have h2 : HasLineDerivAt ℝ (fun y => Z j y l) (z' j l y l) y (EuclideanSpace.single l 1) := by
      have h3 := (((hZ j).differentiable one_ne_zero) y).hasFDerivAt.hasLineDerivAt
        (EuclideanSpace.single l 1)
      exact ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        _ h3)
    have h4 := HasDerivAt.mul h1 h2
    simp only [zero_smul, add_zero] at h4
    exact h4
  have hexp (i : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) :
      k i y • ContinuousLinearMap.adjoint (γ i) (∑ j, γ j (fderiv ℝ v y (Z j y))) =
        ∑ j, ∑ l, T i j ((k i y * Z j y l) • u l y) := by
    have h1 (j) : fderiv ℝ v y (Z j y) = ∑ l, Z j y l • u l y := by
      have h2 := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (Z j y)
      conv_lhs => rw [← h2]
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, u]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_smul, ← map_smul, ← map_smul]
    rfl
  have hint : ∫ y, ∑ i, k i y • ContinuousLinearMap.adjoint (γ i)
      (∑ j, γ j (fderiv ℝ v y (Z j y))) = -∑ i, ∑ j, ∑ l, T i j (∫ y, a i j l y • v y) := by
    simp only [hexp]
    have J (i j l) : Integrable fun y => T i j ((k i y * Z j y l) • u l y) :=
      (T i j).integrable_comp (I1 i j l)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => J i j l, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => J i j l,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => J i j l, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(T i j).integral_comp_comm (I1 i j l), key, map_neg]
  have hbound (i j l) : ‖T i j (∫ y, a i j l y • v y)‖ₑ ≤
      6 * Λ * ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) * ‖v y‖ₑ := by
    rw [hT, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    have h0 : ∀ᵐ y : EuclideanSpace ℝ (Fin 4), y ≠ 0 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h0] with y hy
    rw [enorm_smul, ← mul_assoc]
    by_cases hyv : y ∈ tsupport v
    · refine mul_le_mul' ?_ le_rfl
      refine enorm_deriv_le hδ hy (hZ0 j y hyv) (z' := z' j l y) ?_ i l l
      refine ((fderiv ℝ (Z j) y).le_opNorm _).trans ?_
      rw [PiLp.norm_single, norm_one, mul_one]
      exact hZ1 j y hyv
    · rw [image_eq_zero_of_notMem_tsupport hyv, enorm_zero, mul_zero, mul_zero]
  rw [hint, enorm_neg]
  calc _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, 6 * Λ * ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) * ‖v y‖ₑ :=
        (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (enorm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => (enorm_sum_le _ _).trans
            (Finset.sum_le_sum fun l _ => hbound i j l)))
    _ = 384 * Λ * ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) * ‖v y‖ₑ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        congr 2
        norm_num

/-- **The kernel inequality for variable fields.** -/
theorem IsDiracSymbol.exists_enorm_zero_le_of_fields (h : IsDiracSymbol γ) :
    ∃ C : ℝ≥0, ∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (Λ : ℝ≥0)
      (v : EuclideanSpace ℝ (Fin 4) → V), (∀ j, ContDiff ℝ 1 (X j)) → ContDiff ℝ 1 v →
      HasCompactSupport v →
      (∀ j, ∀ y ∈ tsupport v, ‖X j y - EuclideanSpace.single j 1‖ ≤ Λ * ‖y‖) →
      (∀ j, ∀ y ∈ tsupport v, ‖fderiv ℝ (X j) y‖ ≤ Λ) →
      ‖v 0‖ₑ ≤ C * ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) *
        (‖∑ j, γ j (fderiv ℝ v y (X j y))‖ₑ + Λ * ‖v y‖ₑ) := by
  obtain ⟨C, hC⟩ := exists_enorm_zero_le (V := V)
  refine ⟨C * 384, fun X Λ v hX hv hc hX0 hX1 => (hC v hv.continuous hc
    (384 * ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) * (‖∑ j, γ j (fderiv ℝ v y (X j y))‖ₑ + Λ * ‖v y‖ₑ))
    fun δ hδ => ?_).trans (le_of_eq (by push_cast; rw [mul_assoc]))⟩
  let Z (j : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) := X j y - EuclideanSpace.single j (1 : ℝ)
  have hZ (j) : ContDiff ℝ 1 (Z j) := (hX j).sub contDiff_const
  let K (f : EuclideanSpace ℝ (Fin 4) → W) (y : EuclideanSpace ℝ (Fin 4)) : V :=
    ∑ i, (y i / (‖y‖ ^ 2 + δ) ^ 2) • ContinuousLinearMap.adjoint (γ i) (f y)
  let D (Y : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin 4)) : W := ∑ j, γ j (fderiv ℝ v y (Y j y))
  have hDc (Y : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (hY : ∀ j, Continuous (Y j)) : Integrable (K (D Y)) := by
    have h1 : Continuous (D Y) := continuous_finsetSum _ fun j _ => (γ j).continuous.comp
      ((hv.continuous_fderiv one_ne_zero).clm_apply (hY j))
    have h2 : Continuous (K (D Y)) := continuous_finsetSum _ fun i _ =>
      (Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity).smul
        ((ContinuousLinearMap.adjoint (γ i)).continuous.comp h1)
    refine h2.integrable_of_hasCompactSupport (hc.mono' fun y hy => ?_)
    by_contra hyv
    refine hy ?_
    have h3 : D Y y = 0 := Finset.sum_eq_zero fun j _ => by
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hyv]
      simp
    show ∑ i, _ • ContinuousLinearMap.adjoint (γ i) (D Y y) = 0
    simp [h3]
  have hsub (y) : ∑ i, (y i / (‖y‖ ^ 2 + δ) ^ 2) • ContinuousLinearMap.adjoint (γ i)
      (∑ j, γ j (fderiv ℝ v y (EuclideanSpace.single j 1))) = K (D X) y - K (D Z) y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub, ← map_sub, ← Finset.sum_sub_distrib]
    simp only [Z, map_sub, sub_sub_cancel]
  rw [h.integral_smul_eq hv hc hδ, enorm_neg]
  simp only [hsub]
  rw [integral_sub (hDc X fun j => (hX j).continuous) (hDc Z fun j => (hZ j).continuous)]
  have h1 : ‖∫ y, K (D X) y‖ₑ ≤ ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) * ‖D X y‖ₑ :=
    (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun y => h.enorm_kernel_le hδ y _)
  have h2 : ‖∫ y, K (D Z) y‖ₑ ≤ 384 * Λ * ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) * ‖v y‖ₑ :=
    enorm_integral_fields_le h hδ hZ hv hc hX0 fun j y hy => by
      rw [show Z j = fun y => X j y - EuclideanSpace.single j (1 : ℝ) from rfl, fderiv_sub_const]
      exact hX1 j y hy
  refine (enorm_sub_le).trans ((add_le_add h1 h2).trans ?_)
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖ₑ ^ (-3 : ℝ) * (Λ * ‖v y‖ₑ) := by
    have := hv.continuous.enorm.measurable
    fun_prop
  simp only [mul_add]
  rw [lintegral_add_right _ hm, mul_add]
  refine add_le_add (le_mul_of_one_le_left' (by norm_num)) (le_of_eq ?_)
  rw [mul_assoc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [mul_left_comm]

end FurtherProofs.PropertyP
