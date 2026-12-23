/-
Operators of the form `∂ₜ + T + ρ K` on the line, where `ρ` is one off a short interval.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineOperator

/-!
# Operators on the line with a short gap

Let `T + K` be a symmetric operator which is bounded below.  Then `∂ₜ + T + K` is an isomorphism on
the paths in its domain.  This remains true if `K` is switched off in a short interval of times.

## Main results

* `FurtherProofs.PropertyP.IsLineOperator.norm_le_of_gap`: the estimate.
* `FurtherProofs.PropertyP.IsLineOperator.bijective_of_gap`: the operator is an isomorphism.
-/

open scoped RealInnerProductSpace ENNReal
open Set MeasureTheory
open FarTopology.InstantonClosed (symmOps)

noncomputable section

namespace FurtherProofs.PropertyP

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The square of a path is bounded by the integral of those of the path and its derivative. -/
theorem IsSymmetricPath.norm_sq_le {u u' v : ℝ → 𝓗} (h : IsSymmetricPath u u' v) (t : ℝ) :
    ‖u t‖ ^ 2 ≤ ∫ s, (‖u s‖ ^ 2 + ‖u' s‖ ^ 2) := by
  have hu := h.continuous
  have hu' := h.continuous_deriv
  have h1 : ∀ s, HasDerivAt (fun s => ‖u s‖ ^ 2) (2 * ⟪u s, u' s⟫) s :=
    fun s => (h.hasDerivAt s).norm_sq
  have h2 := h.integrable (f := fun s => 2 * ⟪u s, u' s⟫) (by fun_prop) fun s h0 _ _ => by simp [h0]
  have h3 := h.integrable (f := fun s => ‖u s‖ ^ 2 + ‖u' s‖ ^ 2) (by fun_prop)
    fun s h0 h1 _ => by simp [h0, h1]
  have h4 := integral_Iic_of_hasDerivAt_of_tendsto' (a := t) (fun s _ => h1 s) h2.integrableOn
    (m := 0) (tendsto_const_nhds.congr' ?_)
  · rw [sub_zero] at h4
    rw [← h4]
    refine (setIntegral_mono h2.integrableOn h3.integrableOn fun s => ?_).trans
      (setIntegral_le_integral h3 (.of_forall fun s => by positivity))
    have h5 := real_inner_le_norm (u s) (u' s)
    have h6 := two_mul_le_add_sq ‖u s‖ ‖u' s‖
    beta_reduce
    linarith
  · obtain ⟨R, hR⟩ := h.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    filter_upwards [Filter.eventually_lt_atBot (-|R|)] with s hs
    have h5 : u s = 0 := image_eq_zero_of_notMem_tsupport fun h6 => by
      have h7 := mem_closedBall_zero_iff.1 (hR h6)
      rw [Real.norm_eq_abs] at h7
      linarith [neg_abs_le s, le_abs_self R]
    rw [h5, norm_zero, zero_pow two_ne_zero]

variable {X 𝓔 𝓔' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓔]
  [NormedSpace ℝ 𝓔] [NormedAddCommGroup 𝓔'] [NormedSpace ℝ 𝓔'] {j T : X →L[ℝ] 𝓗} {K : 𝓗 →L[ℝ] 𝓗}
  {i D : 𝓔 →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ)} {i' D' : 𝓔' →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ)}
  {ρ : ℝ → ℝ} {σ c a : ℝ}

/-- The function `ρ` of the time is one off the interval `(-a, a)`, and its distance from one is at
most one. -/
structure IsGap (a : ℝ) (ρ : ℝ → ℝ) : Prop where
  memLp : MemLp ρ ∞ volume
  eq_one {t : ℝ} : a ≤ |t| → ρ t = 1
  abs_sub_le (t : ℝ) : |1 - ρ t| ≤ 1

theorem IsGap.mono {b : ℝ} (h : IsGap a ρ) (hab : a ≤ b) : IsGap b ρ :=
  ⟨h.memLp, fun ht => h.eq_one (hab.trans ht), h.abs_sub_le⟩

/-- **The estimate of the paths.** -/
theorem IsLineOperator.norm_le_of_gap (h : IsLineOperator j T σ i D) (hσ : σ ^ 2 = 1)
    (hρ : IsGap a ρ) (hK : K ∈ symmOps 𝓗) (hc0 : 0 ≤ c) (hc : ∀ a, ‖j a‖ ≤ c * ‖T a + K (j a)‖)
    (ha0 : 0 ≤ a) (ha : 8 * a * (1 + c ^ 2) * ‖K‖ ^ 2 ≤ 1) (x : 𝓔) :
    ‖i x‖ ≤ 2 * c * ‖D x + timeOperator hρ.memLp K (i x)‖ := by
  refine h.induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) x
  rintro x ⟨u, u', v, hu, hx, hx'⟩
  have hcu := hu.continuous
  have hcu' := hu.continuous_deriv
  have hcv := hu.continuous_image
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) ∞ volume :=
    memLp_top_of_bound aestronglyMeasurable_const 1 (.of_forall fun _ => by simp)
  set y := D x + timeOperator hone K (i x) with hy
  have h1 : y =ᵐ[volume] fun t => σ • u' t + (v t + (1 : ℝ) • K (u t)) := by
    filter_upwards [Lp.coeFn_add (D x) (timeOperator hone K (i x)), hx',
      coeFn_timeOperator hone K hx] with t h1 h2 h3
    rw [hy, h1, Pi.add_apply, h2, h3, add_assoc]
  have hQ : ‖y‖ ^ 2 = ∫ t, (‖u' t‖ ^ 2 + ‖v t + K (u t)‖ ^ 2) := by
    have h2 := hu.integral_add hK (ρ := fun _ => 1) contDiff_const hσ
    simp only [deriv_const, zero_mul, integral_zero, mul_zero, add_zero, one_smul] at h2
    rw [norm_sq_eq_integral h1, h2]
    simp only [one_smul]
  have hi := hu.integrable (f := fun t => ‖u' t‖ ^ 2 + ‖v t + K (u t)‖ ^ 2) (by fun_prop)
    fun t h0 h1 h2 => by simp [h0, h1, h2]
  have hiu := hu.integrable (f := fun t => ‖u t‖ ^ 2 + ‖u' t‖ ^ 2) (by fun_prop)
    fun t h0 h1 _ => by simp [h0, h1]
  have hcu2 : ∀ t, ‖u t‖ ^ 2 ≤ c ^ 2 * ‖v t + K (u t)‖ ^ 2 := fun t => by
    obtain ⟨b, hb, hb'⟩ := hu.exists_eq t
    rw [← mul_pow, ← hb, ← hb']
    exact pow_le_pow_left₀ (norm_nonneg _) (hc b) 2
  -- the norm of the path
  have h2 : ‖i x‖ ^ 2 ≤ c ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sq_eq_integral hx, hQ, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun t => by positivity) (hi.const_mul _)
      (.of_forall fun t => (hcu2 t).trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  -- the supremum of the path
  have h3 : ∀ t, ‖u t‖ ^ 2 ≤ (1 + c ^ 2) * ‖y‖ ^ 2 := fun t => by
    refine (hu.norm_sq_le t).trans ?_
    rw [hQ, ← integral_const_mul]
    refine integral_mono hiu (hi.const_mul _) fun t => ?_
    have h4 := hcu2 t
    have h5 : 0 ≤ c ^ 2 * ‖u' t‖ ^ 2 := by positivity
    have h6 : 0 ≤ ‖v t + K (u t)‖ ^ 2 := by positivity
    beta_reduce
    linarith
  -- the gap
  set z := D x + timeOperator hρ.memLp K (i x) with hz
  have h4 : ‖y - z‖ ^ 2 ≤ ‖y‖ ^ 2 / 4 := by
    have h5 : y - z =ᵐ[volume] fun t => (1 - ρ t) • K (u t) := by
      have h6 : y - z = timeOperator hone K (i x) - timeOperator hρ.memLp K (i x) := by
        rw [hy, hz, add_sub_add_left_eq_sub]
      rw [h6]
      filter_upwards [Lp.coeFn_sub (timeOperator hone K (i x)) (timeOperator hρ.memLp K (i x)),
        coeFn_timeOperator hone K hx, coeFn_timeOperator hρ.memLp K hx] with t h7 h8 h9
      rw [h7, Pi.sub_apply, h8, h9, sub_smul]
    rw [norm_sq_eq_integral h5]
    set m := ‖K‖ ^ 2 * ((1 + c ^ 2) * ‖y‖ ^ 2)
    have hm : 0 ≤ m := by positivity
    refine (integral_mono_of_nonneg (g := (Icc (-a) a).indicator fun _ => m)
      (.of_forall fun t => by positivity) ((integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by simp))) (.of_forall fun t => ?_)).trans ?_
    · by_cases ht : t ∈ Icc (-a) a
      · rw [indicator_of_mem ht, norm_smul, mul_pow]
        have h6 : ‖1 - ρ t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hρ.abs_sub_le t)
        have h7 : ‖K (u t)‖ ^ 2 ≤ m := by
          refine (pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (h3 t) (by positivity)
        exact (mul_le_mul h6 h7 (by positivity) zero_le_one).trans_eq (one_mul m)
      · rw [indicator_of_notMem ht, hρ.eq_one (le_of_not_gt fun h6 => ht (abs_le.1 h6.le)),
          sub_self, zero_smul, norm_zero, zero_pow two_ne_zero]
    · rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      have h6 := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖y‖)
      simp only [m]
      linarith
  have h5 : ‖y - z‖ ≤ ‖y‖ / 2 := by
    refine le_of_sq_le_sq (h4.trans_eq ?_) (by positivity)
    ring
  have h6 : ‖i x‖ ≤ c * ‖y‖ := by
    refine le_of_sq_le_sq (h2.trans_eq ?_) (by positivity)
    ring
  have h7 := norm_le_norm_add_norm_sub' y z
  nlinarith [norm_nonneg y]

variable [CompleteSpace 𝓗] [CompleteSpace 𝓔]

/-- **The operator with a short gap is an isomorphism.** -/
theorem IsLineOperator.bijective_of_gap (h : IsLineOperator j T 1 i D)
    (h' : IsLineOperator j T (-1) i' D') (hD : IsAdjointPair i D i' D') (hρ : IsGap a ρ)
    (hK : K ∈ symmOps 𝓗) (hc0 : 0 ≤ c) (hc : ∀ a, ‖j a‖ ≤ c * ‖T a + K (j a)‖) (ha0 : 0 ≤ a)
    (ha : 8 * a * (1 + c ^ 2) * ‖K‖ ^ 2 ≤ 1) {C : ℝ} (hC : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖i x‖)) :
    Function.Bijective (D + timeOperator hρ.memLp K ∘L i) := by
  set B := timeOperator hρ.memLp K
  have h1 : ∀ x, ‖x‖ ≤ |C| * (1 + (‖B‖ + 1) * (2 * c)) * ‖(D + B ∘L i) x‖ := fun x => by
    have h1 : ‖i x‖ ≤ 2 * c * ‖(D + B ∘L i) x‖ :=
      h.norm_le_of_gap (one_pow 2) hρ hK hc0 hc ha0 ha x
    have h2 : ‖D x‖ ≤ ‖(D + B ∘L i) x‖ + ‖B‖ * ‖i x‖ := by
      have h3 : D x = (D + B ∘L i) x - B (i x) := (add_sub_cancel_right _ _).symm
      rw [h3]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (B.le_opNorm _))
    refine (hC x).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg B)]
  have h2 := (D + B ∘L i).antilipschitz_of_bound (K := (|C| * (1 + (‖B‖ + 1) * (2 * c))).toNNReal)
    fun x => (h1 x).trans_eq (by rw [Real.coe_toNNReal _ (by positivity)])
  suffices h3 : (D + B ∘L i).range = ⊤ from ⟨h2.injective, LinearMap.range_eq_top.1 h3⟩
  have : CompleteSpace (D + B ∘L i).range :=
    (h2.isClosed_range (D + B ∘L i).uniformContinuous).completeSpace_coe
  refine Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
  obtain ⟨y, rfl, hy⟩ := hD.exists_eq w (-B w) fun x => by
    have h4 : ⟪D x + B (i x), w⟫ = 0 := hw _ ⟨x, rfl⟩
    rw [inner_add_left, timeOperator_mem_symmOps hρ.memLp hK, real_inner_comm,
      real_inner_comm (B w)] at h4
    rw [inner_neg_left]
    exact eq_neg_of_add_eq_zero_left h4
  have h4 := h'.norm_le_of_gap (by norm_num) hρ hK hc0 hc ha0 ha y
  rwa [hy, neg_add_cancel, norm_zero, mul_zero, norm_le_zero_iff] at h4

end FurtherProofs.PropertyP
