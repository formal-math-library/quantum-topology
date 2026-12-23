/-
The kernel of an operator of Dirac type with constant coefficients on Euclidean four-space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracSymbol
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# The kernel inequality

For a symbol `γ` of Dirac type the operator `D v = ∑ i, γ i (∂ᵢ v)` on Euclidean four-space has the
fundamental solution `x ↦ -∑ i, xᵢ (γ i)† / (2 π² ‖x‖ ^ 4)`.  So a function of compact support is
bounded by the integral of `‖x - y‖ ^ (-3) ‖D v y‖`.

## Main results

* `FurtherProofs.PropertyP.IsDiracSymbol.norm_sum_smul`: the symbol is an isometry in each
  direction.
* `FurtherProofs.PropertyP.IsDiracSymbol.exists_enorm_le_lintegral`: the kernel inequality.
-/

open MeasureTheory Module Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The symbol is an isometry, up to the length of the covector, in each direction. -/
theorem IsDiracSymbol.norm_sum_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → V →L[ℝ] W}
    (h : IsDiracSymbol γ) (x : EuclideanSpace ℝ ι) (p : V) : ‖∑ i, x i • γ i p‖ = ‖x‖ * ‖p‖ := by
  have h1 : ‖∑ i, x i • γ i p‖ ^ 2 = ∑ i, ∑ j, x i * x j * ⟪γ i p, γ j p⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have h2 : ‖∑ i, x i • γ i p‖ ^ 2 = ∑ i, ∑ j, x i * x j * ⟪γ j p, γ i p⟫ := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (x j)]
  have h3 : ‖∑ i, x i • γ i p‖ ^ 2 + ‖∑ i, x i • γ i p‖ ^ 2 = 2 * (‖x‖ * ‖p‖) ^ 2 := by
    nth_rewrite 1 [h1]
    rw [h2, ← Finset.sum_add_distrib, mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · rw [← mul_add, h.inner_add_inner, if_pos rfl, real_inner_self_eq_norm_sq,
        Real.norm_eq_abs, sq_abs]
      ring
    · intro j _ hj
      rw [← mul_add, h.inner_add_inner, if_neg hj.symm, mul_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  have key : ‖∑ i, x i • γ i p‖ ^ 2 = (‖x‖ * ‖p‖) ^ 2 := by linarith
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key

section Kernel

variable {γ : Fin 4 → V →L[ℝ] W}

/-- The derivative of the smoothed kernel `x ↦ xᵢ / (‖x‖ ^ 2 + δ) ^ 2` along a coordinate. -/
theorem hasLineDerivAt_kernel {δ : ℝ} (hδ : 0 < δ) (i j : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    HasLineDerivAt ℝ (fun x : EuclideanSpace ℝ (Fin 4) => x i / (‖x‖ ^ 2 + δ) ^ 2)
      ((if i = j then 1 else 0) / (‖x‖ ^ 2 + δ) ^ 2 - 4 * x i * x j / (‖x‖ ^ 2 + δ) ^ 3) x
      (EuclideanSpace.single j 1) := by
  have h1 (t : ℝ) : ‖x + t • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * t * x j + t ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
    simp
    ring
  have h2 (t : ℝ) : (x + t • EuclideanSpace.single j (1 : ℝ)) i =
      x i + t * if i = j then 1 else 0 := by
    simp
  have h5 : 0 < ‖x‖ ^ 2 + δ := by positivity
  rw [HasLineDerivAt]
  simp only [h1, h2]
  have h0 : (‖x‖ ^ 2 + 2 * 0 * x j + 0 ^ 2 + δ) ^ 2 ≠ 0 := by simpa using h5.ne'
  have h3 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * x j + t ^ 2 + δ) (2 * x j) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x j)).const_add (‖x‖ ^ 2)).add
      ((hasDerivAt_id (0 : ℝ)).pow 2) |>.add_const δ
    simpa using this
  have h4 : HasDerivAt (fun t : ℝ => x i + t * if i = j then 1 else 0)
      (if i = j then 1 else 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (x i)
  refine (h4.div (h3.pow 2) h0).congr_deriv ?_
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  field_simp
  split_ifs <;> simp <;> ring

/-- A symmetric matrix of scalars contracts the symbol and its adjoint to the trace. -/
private theorem sum_sum_smul_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → V →L[ℝ] W}
    (h : IsDiracSymbol γ) {s : ι → ι → ℝ} (hs : ∀ i j, s i j = s j i) (p : V) :
    ∑ i, ∑ j, s i j • ContinuousLinearMap.adjoint (γ i) (γ j p) = (∑ i, s i i) • p := by
  have h1 : ∑ i, ∑ j, s i j • ContinuousLinearMap.adjoint (γ i) (γ j p) =
      ∑ i, ∑ j, s i j • ContinuousLinearMap.adjoint (γ j) (γ i p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  have h2 : (2 : ℝ) • ∑ i, ∑ j, s i j • ContinuousLinearMap.adjoint (γ i) (γ j p) =
      (2 : ℝ) • (∑ i, s i i) • p := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    rw [← Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · rw [← smul_add, h.adjoint_apply_add, if_pos rfl, smul_comm]
    · intro j _ hj
      rw [← smul_add, h.adjoint_apply_add, if_neg hj.symm, zero_smul, smul_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h2

/-- **The smoothed representation formula.** -/
theorem IsDiracSymbol.integral_smul_eq (h : IsDiracSymbol γ) {v : EuclideanSpace ℝ (Fin 4) → V}
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) {δ : ℝ} (hδ : 0 < δ) :
    ∫ y, (4 * δ / (‖y‖ ^ 2 + δ) ^ 3) • v y =
      -∫ y : EuclideanSpace ℝ (Fin 4), ∑ i, (y i / (‖y‖ ^ 2 + δ) ^ 2) •
        ContinuousLinearMap.adjoint (γ i)
          (∑ j, γ j (fderiv ℝ v y (EuclideanSpace.single j 1))) := by
  have hq (y : EuclideanSpace ℝ (Fin 4)) : ‖y‖ ^ 2 + δ ≠ 0 := by positivity
  let k (i : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : ℝ := y i / (‖y‖ ^ 2 + δ) ^ 2
  let k' (i j : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
    (if i = j then 1 else 0) / (‖y‖ ^ 2 + δ) ^ 2 - 4 * y i * y j / (‖y‖ ^ 2 + δ) ^ 3
  let u (j : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : V := fderiv ℝ v y (EuclideanSpace.single j 1)
  have hk (i) : Continuous (k i) :=
    Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hq y)
  have hk' (i j) : Continuous (k' i j) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hq y)).sub
      (Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hq y))
  have hu (j) : Continuous (u j) := (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcu (j) : HasCompactSupport (u j) := hc.fderiv_apply ℝ _
  have I1 (i j) : Integrable fun y => k i y • u j y :=
    ((hk i).smul (hu j)).integrable_of_hasCompactSupport (hcu j).smul_left
  have I2 (i j) : Integrable fun y => k' i j y • v y :=
    ((hk' i j).smul hv.continuous).integrable_of_hasCompactSupport hc.smul_left
  have key (i j) : ∫ y, k i y • u j y = -∫ y, k' i j y • v y :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (I2 i j) (I1 i j)
      (((hk i).smul hv.continuous).integrable_of_hasCompactSupport hc.smul_left)
      (fun y _ => hasLineDerivAt_kernel hδ i j y)
      fun y _ => ((hv.differentiable one_ne_zero) y).hasFDerivAt.hasLineDerivAt _
  have h1 (i j) : ∫ y, k i y • ContinuousLinearMap.adjoint (γ i) (γ j (u j y)) =
      -∫ y, k' i j y • ContinuousLinearMap.adjoint (γ i) (γ j (v y)) := by
    have e1 := (ContinuousLinearMap.adjoint (γ i) ∘L γ j).integral_comp_comm (I1 i j)
    have e2 := (ContinuousLinearMap.adjoint (γ i) ∘L γ j).integral_comp_comm (I2 i j)
    simp only [ContinuousLinearMap.comp_apply, map_smul] at e1 e2
    rw [e1, e2, key, map_neg, map_neg]
  have J1 (i j) : Integrable fun y => k i y • ContinuousLinearMap.adjoint (γ i) (γ j (u j y)) := by
    simpa only [ContinuousLinearMap.comp_apply, map_smul] using
      (ContinuousLinearMap.adjoint (γ i) ∘L γ j).integrable_comp (I1 i j)
  have J2 (i j) : Integrable fun y => k' i j y • ContinuousLinearMap.adjoint (γ i) (γ j (v y)) := by
    simpa only [ContinuousLinearMap.comp_apply, map_smul] using
      (ContinuousLinearMap.adjoint (γ i) ∘L γ j).integrable_comp (I2 i j)
  have h2 : ∫ y, ∑ i, ∑ j, k i y • ContinuousLinearMap.adjoint (γ i) (γ j (u j y)) =
      -∫ y, ∑ i, ∑ j, k' i j y • ContinuousLinearMap.adjoint (γ i) (γ j (v y)) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => J1 i j,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => J2 i j,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => J1 i j, integral_finsetSum _ fun j _ => J2 i j,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h1 i j
  have h3 (y : EuclideanSpace ℝ (Fin 4)) :
      ∑ i, ∑ j, k' i j y • ContinuousLinearMap.adjoint (γ i) (γ j (v y)) =
        (4 * δ / (‖y‖ ^ 2 + δ) ^ 3) • v y := by
    rw [sum_sum_smul_adjoint h fun i j => ?_]
    · congr 1
      have hy : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
      have : ∑ i, k' i i y = 4 / (‖y‖ ^ 2 + δ) ^ 2 - 4 * (∑ i, y i ^ 2) / (‖y‖ ^ 2 + δ) ^ 3 := by
        simp only [k', if_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Finset.mul_sum, Finset.sum_div]
        congr 1
        · simp
          ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, ← hy]
      have := hq y
      field_simp
      ring
    · simp only [k', eq_comm (a := i)]
      ring
  simp only [h3] at h2
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero, ← h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_sum, Finset.smul_sum]
  rfl

/-- The smoothed kernel is below the kernel. -/
private theorem ofReal_div_le {δ : ℝ} (hδ : 0 < δ) (y : EuclideanSpace ℝ (Fin 4)) :
    ENNReal.ofReal (‖y‖ / (‖y‖ ^ 2 + δ) ^ 2) ≤ ‖y‖ₑ ^ (-3 : ℝ) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos h0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_neg h0.le, div_le_iff₀ (by positivity)]
  norm_cast
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_succ', pow_succ']
  calc ‖y‖ * ‖y‖ ^ 3 = (‖y‖ ^ 2) ^ 2 := by ring
    _ ≤ (‖y‖ ^ 2 + δ) ^ 2 := by gcongr; linarith

/-- The size of the smoothed kernel. -/
theorem IsDiracSymbol.enorm_kernel_le (h : IsDiracSymbol γ) {δ : ℝ} (hδ : 0 < δ)
    (y : EuclideanSpace ℝ (Fin 4)) (w : W) :
    ‖∑ i, (y i / (‖y‖ ^ 2 + δ) ^ 2) • ContinuousLinearMap.adjoint (γ i) w‖ₑ ≤
      ‖y‖ₑ ^ (-3 : ℝ) * ‖w‖ₑ := by
  have h6 := h.adjoint.norm_sum_smul (((‖y‖ ^ 2 + δ) ^ 2)⁻¹ • y) w
  simp only [_root_.neg_apply, smul_neg, Finset.sum_neg_distrib, norm_neg, PiLp.smul_apply,
    smul_eq_mul, inv_mul_eq_div] at h6
  rw [← ofReal_norm, h6, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
    ENNReal.ofReal_mul (by positivity), ofReal_norm w]
  exact mul_le_mul' (ofReal_div_le hδ y) le_rfl

omit [FiniteDimensional ℝ V] in
/-- The value at the origin is bounded by the smoothed values. -/
theorem exists_enorm_zero_le [CompleteSpace V] :
    ∃ C : ℝ≥0, ∀ v : EuclideanSpace ℝ (Fin 4) → V, Continuous v → HasCompactSupport v →
      ∀ B : ℝ≥0∞, (∀ δ : ℝ, 0 < δ → ‖∫ y, (4 * δ / (‖y‖ ^ 2 + δ) ^ 3) • v y‖ₑ ≤ B) →
        ‖v 0‖ₑ ≤ C * B := by
  let ψ (y : EuclideanSpace ℝ (Fin 4)) : ℝ := 4 * (1 + ‖y‖ ^ 2) ^ (-(6 : ℝ) / 2)
  have hψ (y) : ψ y = 4 / (1 + ‖y‖ ^ 2) ^ 3 := by
    show 4 * (1 + ‖y‖ ^ 2) ^ (-(6 : ℝ) / 2) = _
    rw [show -(6 : ℝ) / 2 = -(3 : ℕ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, div_eq_mul_inv]
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hI : Integrable ψ := (integrable_rpow_neg_one_add_norm_sq (by rw [h4]; norm_num)).const_mul 4
  have hpos (y) : 0 < ψ y := by rw [hψ]; positivity
  have hc : 0 < ∫ y, ψ y := by
    rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) hI,
      Function.support_eq_univ fun y => (hpos y).ne']
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  refine ⟨((∫ y, ψ y)⁻¹).toNNReal, fun v hv hs B hB => ?_⟩
  have hlim : Tendsto (fun c : ℝ => ∫ y, (c ^ 4 * ((∫ y, ψ y)⁻¹ * ψ (c • y))) • v y) atTop
      (𝓝 (v 0)) := by
    have := tendsto_integral_comp_smul_smul_of_integrable (μ := volume) (g := v)
      (φ := fun y => (∫ y, ψ y)⁻¹ * ψ y) (fun y => mul_nonneg (inv_nonneg.2 hc.le) (hpos y).le)
      (by rw [integral_const_mul, inv_mul_cancel₀ hc.ne']) ?_
      (hv.integrable_of_hasCompactSupport hs) hv.continuousAt
    · simpa only [h4] using this
    · have h2 : Tendsto (fun y : EuclideanSpace ℝ (Fin 4) => (∫ y, ψ y)⁻¹ * (4 * (‖y‖ ^ 2)⁻¹))
          (Bornology.cobounded _) (𝓝 0) := by
        have := ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_norm_cobounded_atTop (E := EuclideanSpace ℝ (Fin 4)))).inv_tendsto_atTop
        simpa using (this.const_mul 4).const_mul (∫ y, ψ y)⁻¹
      refine squeeze_zero (fun y => mul_nonneg (by positivity)
        (mul_nonneg (inv_nonneg.2 hc.le) (hpos y).le)) (fun y => ?_) h2
      rw [h4, hψ, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_assoc, inv_mul_eq_div, mul_comm,
        mul_le_mul_iff_right₀ four_pos, le_div_iff₀ (by positivity)]
      calc ‖y‖ ^ 4 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 3 := by ring
        _ ≤ (1 + ‖y‖ ^ 2) ^ 3 := by gcongr; linarith
  refine le_of_tendsto hlim.enorm ?_
  filter_upwards [Ioi_mem_atTop 0] with c (hc0 : 0 < c)
  have h5 (y : EuclideanSpace ℝ (Fin 4)) : c ^ 4 * ((∫ y, ψ y)⁻¹ * ψ (c • y)) =
      (∫ y, ψ y)⁻¹ * (4 * (c ^ 2)⁻¹ / (‖y‖ ^ 2 + (c ^ 2)⁻¹) ^ 3) := by
    rw [hψ, norm_smul, Real.norm_of_nonneg hc0.le, mul_left_comm]
    congr 1
    have : ‖y‖ ^ 2 + (c ^ 2)⁻¹ = (1 + (c * ‖y‖) ^ 2) / c ^ 2 := by
      field_simp
      ring
    rw [this]
    field_simp
  simp only [h5, mul_smul]
  rw [integral_smul, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hc.le)]
  exact mul_le_mul' le_rfl (hB _ (by positivity))

/-- The kernel inequality at the origin. -/
private theorem enorm_zero_le_lintegral (h : IsDiracSymbol γ) :
    ∃ C : ℝ≥0, ∀ v : EuclideanSpace ℝ (Fin 4) → V, ContDiff ℝ 1 v → HasCompactSupport v →
      ‖v 0‖ₑ ≤ C * ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) *
        ‖∑ j, γ j (fderiv ℝ v y (EuclideanSpace.single j 1))‖ₑ := by
  obtain ⟨C, hC⟩ := exists_enorm_zero_le (V := V)
  refine ⟨C, fun v hv hs => hC v hv.continuous hs _ fun δ hδ => ?_⟩
  rw [h.integral_smul_eq hv hs hδ, enorm_neg]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  exact (h.enorm_kernel_le hδ y _)

/-- **The kernel inequality**: a function of compact support is bounded by the integral of
`‖y - x‖ ^ (-3)` times its image under the operator of Dirac type. -/
theorem IsDiracSymbol.exists_enorm_le_lintegral (h : IsDiracSymbol γ) :
    ∃ C : ℝ≥0, ∀ v : EuclideanSpace ℝ (Fin 4) → V, ContDiff ℝ 1 v → HasCompactSupport v → ∀ x,
      ‖v x‖ₑ ≤ C * ∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) *
        ‖∑ j, γ j (fderiv ℝ v y (EuclideanSpace.single j 1))‖ₑ := by
  obtain ⟨C, hC⟩ := enorm_zero_le_lintegral h
  refine ⟨C, fun v hv hs x => ?_⟩
  have h1 := hC (fun y => v (y + x)) (hv.comp (contDiff_id.add contDiff_const))
    (hs.comp_homeomorph (Homeomorph.addRight x))
  simp only [zero_add, fderiv_comp_add_right] at h1
  refine h1.trans (mul_le_mul' le_rfl (le_of_eq ?_))
  rw [← lintegral_add_right_eq_self (fun y => ‖y - x‖ₑ ^ (-3 : ℝ) *
    ‖∑ j, γ j (fderiv ℝ v y (EuclideanSpace.single j 1))‖ₑ) x]
  simp only [add_sub_cancel_right]

end Kernel

end FurtherProofs.PropertyP
