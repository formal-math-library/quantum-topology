/-
Interior sup bounds for operators of Dirac type with a small multiple of the derivative.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Sup
import Canon.Lemmas.FurtherProofs.PropertyP.Local.DerivativeBound
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Interior sup bounds with a small multiple of the derivative

Let `D v = ∑ j, γ j (X j v)` be an operator of Dirac type on a ball of Euclidean four-space, and let
`‖D v‖ ≤ B (1 + ‖v‖ + ‖v‖ ^ 2) + ν ‖dv‖` with a small constant `ν`.  If the integral of `‖v‖ ^ 4` is
small, then `v` is small on the ball of half the radius.  The derivative of a function with compact
support is bounded by `D` in `L⁸`, and `‖y‖ ^ (-3)` is integrable with the dual exponent; so the
last term changes the value at the centre of a ball by a small multiple of the supremum only.

## Main results

* `FurtherProofs.PropertyP.IsDiracSymbol.exists_norm_zero_le_of_gradient`: the value at the centre
  of a ball, constant coefficients.
* `FurtherProofs.PropertyP.IsDiracSymbol.exists_norm_le_of_small_of_gradient`: the interior bound.
-/

open MeasureTheory Topology Metric Set
open scoped Convolution ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Smooth approximation** of a function of class `C¹` with compact support and of its
derivative. -/
theorem exists_contDiff_norm_fderiv_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {a : E → F}
    (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) {η : ℝ} (hη : 0 < η) :
    ∃ b : E → F, ContDiff ℝ ∞ b ∧ tsupport b ⊆ cthickening 1 (tsupport a) ∧
      ∀ x, ‖fderiv ℝ b x - fderiv ℝ a x‖ ≤ η := by
  borelize E
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1
    ((hc.fderiv ℝ).uniformContinuous_of_continuous (ha.continuous_fderiv one_ne_zero)) η hη
  let φ : ContDiffBump (0 : E) :=
    ⟨min δ 1 / 2, min δ 1, by positivity, half_lt_self (by positivity)⟩
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let μ : Measure E := .addHaar
  refine ⟨φ.normed μ ⋆[L, μ] a, φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed ha.continuous.locallyIntegrable, ?_, fun x => ?_⟩
  · refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    obtain ⟨s, hs, t, ht, rfl⟩ := support_convolution_subset _ hx
    rw [φ.support_normed_eq, mem_ball_zero_iff] at hs
    refine mem_cthickening_of_dist_le _ t _ _ (subset_tsupport _ ht) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact hs.le.trans (min_le_right _ _)
  · rw [(hc.hasFDerivAt_convolution_right L (φ.continuous_normed (μ := μ)).locallyIntegrable ha
      x).fderiv, ← dist_eq_norm]
    exact φ.dist_normed_convolution_le (ha.continuous_fderiv one_ne_zero).aestronglyMeasurable
      fun y hy => (hd ((mem_ball.1 hy).trans_le (min_le_left _ _))).le

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}

/-- The `Lᵖ` norm of a bounded function which vanishes outside `K`. -/
theorem eLpNorm_le_of_norm_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {K : Set α} {u : α → F} {η : ℝ} (h0 : ∀ x ∉ K, u x = 0)
    (hu : ∀ x, ‖u x‖ ≤ η) (p : ℝ≥0∞) :
    eLpNorm u p μ ≤ μ K ^ p.toReal⁻¹ * ENNReal.ofReal η := by
  rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun x hx => by_contra fun h => hx (h0 x h)]
  refine (eLpNorm_le_of_ae_bound (ae_of_all _ hu)).trans (le_of_eq ?_)
  rw [Measure.restrict_apply_univ]

/-- The same bound for functions of class `C¹`. -/
theorem IsDiracSymbol.exists_eLpNorm_pd_le_of_contDiff (h : IsDiracSymbol γ) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ a : EuclideanSpace ℝ (Fin 4) → V, ContDiff ℝ 1 a → HasCompactSupport a →
      ∀ j, eLpNorm (Local.pd j a) (2 ^ (k + 1)) volume ≤
        C * eLpNorm (fun x => ∑ i, γ i (Local.pd i a x)) (2 ^ (k + 1)) volume := by
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_pd_le k
  refine ⟨C, fun a ha hc j => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_⟩
  set p : ℝ≥0∞ := 2 ^ (k + 1)
  have hp : 1 ≤ p := one_le_pow_of_one_le' one_le_two _
  set K := cthickening 1 (tsupport a)
  have hK : IsCompact K := hc.isCompact.cthickening
  set M : ℝ≥0∞ := volume K ^ p.toReal⁻¹
  have hM : (4 * C + 1) * M ≠ ⊤ := ENNReal.mul_ne_top (by finiteness)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne)
  set η : ℝ := ε / (((4 * C + 1) * M).toReal + 1)
  have hη : 0 < η := by positivity
  have hηM : (4 * C + 1) * M * ENNReal.ofReal η ≤ ε := by
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_coe_nnreal (p := ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hε.le, (NNReal.coe_nonneg ε)]
  obtain ⟨b, hb, hbs, hb'⟩ := exists_contDiff_norm_fderiv_sub_le ha hc hη
  have hbc : HasCompactSupport b := hK.of_isClosed_subset (isClosed_tsupport _) hbs
  have h1 (i x) : ‖Local.pd i a x - Local.pd i b x‖ ≤ η := by
    have h2 := (fderiv ℝ b x - fderiv ℝ a x).le_opNorm (EuclideanSpace.single i 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h2
    rw [norm_sub_rev]
    exact h2.trans (hb' x)
  have h2 (i) : ∀ x ∉ K, Local.pd i a x - Local.pd i b x = 0 := fun x hx => by
    rw [Local.pd_eq_zero_of_notMem (fun h => hx (self_subset_cthickening _ h)),
      Local.pd_eq_zero_of_notMem (fun h => hx (hbs h)), sub_zero]
  have ca (i) : Continuous (Local.pd i a) := Local.continuous_pd ha i
  have cb (i) : Continuous (Local.pd i b) := Local.continuous_pd (hb.of_le (by simp)) i
  let D (u : EuclideanSpace ℝ (Fin 4) → V) (x : EuclideanSpace ℝ (Fin 4)) : W :=
    ∑ i, γ i (Local.pd i u x)
  have cD {u} (hu : ∀ i, Continuous (Local.pd i u)) : Continuous (D u) :=
    continuous_finsetSum _ fun i _ => (γ i).continuous.comp (hu i)
  have h3 (x) : (D b - D a) x = -∑ i, γ i (Local.pd i a x - Local.pd i b x) := by
    simp only [D, Pi.sub_apply, map_sub, Finset.sum_sub_distrib, neg_sub]
  have h4 : eLpNorm (D b) p volume ≤ eLpNorm (D a) p volume + M * ENNReal.ofReal (4 * η) := by
    have h5 := eLpNorm_add_le (cD ca).aestronglyMeasurable (μ := volume)
      ((cD cb).sub (cD ca)).aestronglyMeasurable hp
    rw [add_sub_cancel] at h5
    refine h5.trans (add_le_add le_rfl (eLpNorm_le_of_norm_le (fun x hx => ?_) (fun x => ?_) p))
    · rw [h3]
      simp [h2 _ x hx]
    · rw [h3, norm_neg]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
        (h.norm_map i _).le.trans (h1 i x)).trans (le_of_eq ?_))
      simp
  have h5 := eLpNorm_add_le (cb j).aestronglyMeasurable (μ := volume)
    ((ca j).sub (cb j)).aestronglyMeasurable hp
  rw [add_sub_cancel] at h5
  calc eLpNorm (Local.pd j a) p volume ≤ C * eLpNorm (D b) p volume + M * ENNReal.ofReal η :=
        h5.trans (add_le_add (hC b hb hbc j) (eLpNorm_le_of_norm_le (h2 j) (h1 j) p))
    _ ≤ C * (eLpNorm (D a) p volume + M * ENNReal.ofReal (4 * η)) + M * ENNReal.ofReal η := by
        gcongr
    _ = C * eLpNorm (D a) p volume + (4 * C + 1) * M * ENNReal.ofReal η := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring
    _ ≤ _ := by gcongr

/-- The kernel applied to a function which is in `L⁸` on the unit ball. -/
theorem exists_lintegral_kernel_mul_le : ∃ M : ℝ≥0, ∀ u : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞,
    Measurable u → ∫⁻ y in ball 0 1, ‖y‖ₑ ^ (-3 : ℝ) * u y ≤
      M * (∫⁻ y, u y ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
  have h0 : ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 4)) 1, (‖y‖ₑ ^ (-3 : ℝ)) ^ (8 / 7 : ℝ) ≠ ⊤ := by
    have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖ ^ (-24 / 7 : ℝ))
        (ball 0 1) := by
      refine (integrableOn_fun_norm_addHaar (μ := volume) (f := fun y => y ^ (-24 / 7 : ℝ))).2 ?_
      rw [finrank_euclideanSpace_fin]
      refine (integrableOn_congr_fun (fun y hy => ?_) measurableSet_Ioo).2
        ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -3 / 7) one_pos).2 (by norm_num))
      rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1]
      norm_num
    refine (lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) h1.2).ne
    have h2 : ∀ᵐ y : EuclideanSpace ℝ (Fin 4) ∂volume.restrict (ball 0 1), y ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [h2] with y hy
    rw [← ENNReal.rpow_mul, Real.enorm_of_nonneg (by positivity),
      ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy), ofReal_norm]
    norm_num
  have hpq : (8 / 7 : ℝ).HolderConjugate 8 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨((∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 4)) 1, (‖y‖ₑ ^ (-3 : ℝ)) ^ (8 / 7 : ℝ)) ^
    (1 / (8 / 7) : ℝ)).toNNReal, fun u hu => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) h0)]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball 0 1)) hpq
    (measurable_enorm.pow_const (-3 : ℝ)).aemeasurable hu.aemeasurable).trans ?_
  gcongr
  exact Measure.restrict_le_self

/-- The norm of a linear map is at most the sum of the norms of its values on the basis. -/
theorem norm_le_sum_apply_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] F) : ‖L‖ ≤ ∑ j, ‖L (EuclideanSpace.single j 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun y => ?_
  have h1 := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y
  conv_lhs => rw [← h1]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y j) (norm_nonneg _)

/-- **The derivative in `L⁸`** of a function with support in the unit ball. -/
theorem IsDiracSymbol.exists_eLpNorm_fderiv_le (h : IsDiracSymbol γ) : ∃ (ν : ℝ) (C : ℝ≥0), 0 < ν ∧
    ∀ g : EuclideanSpace ℝ (Fin 4) → V, ContDiff ℝ 1 g → tsupport g ⊆ ball 0 1 → ∀ s : ℝ, 0 ≤ s →
      (∀ y, ‖∑ j, γ j (Local.pd j g y)‖ ≤ s + ν * ‖fderiv ℝ g y‖) →
        eLpNorm (fderiv ℝ g) 8 volume ≤ C * ENNReal.ofReal s := by
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_pd_le_of_contDiff 2
  rw [show (2 ^ (2 + 1) : ℝ≥0∞) = 8 by norm_num] at hC
  set θ : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (8 : ℝ≥0∞).toReal⁻¹
  have hθ : θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  refine ⟨1 / (8 * C + 1), 8 * C * θ.toNNReal, by positivity, fun g hg hgs s hs hD => ?_⟩
  set ν : ℝ := 1 / (8 * C + 1)
  have hν : 0 < ν := by positivity
  have hgc : HasCompactSupport g := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport _) (hgs.trans ball_subset_closedBall)
  have hc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hN : eLpNorm (fderiv ℝ g) 8 volume ≠ ⊤ :=
    (hc.memLp_of_hasCompactSupport (hgc.fderiv ℝ)).2.ne
  set N := eLpNorm (fderiv ℝ g) 8 volume
  have h1 : N ≤ ∑ j, eLpNorm (Local.pd j g) 8 volume := by
    refine (eLpNorm_mono_real fun x => norm_le_sum_apply_single (fderiv ℝ g x)).trans ?_
    have h4 := eLpNorm_sum_le (μ := volume) (p := 8) (s := Finset.univ)
      (f := fun j x => ‖Local.pd j g x‖)
      (fun j _ => (Local.continuous_pd hg j).norm.aestronglyMeasurable) (by norm_num)
    simp only [eLpNorm_norm] at h4
    refine le_of_eq_of_le (congrArg (fun u => eLpNorm u 8 volume) ?_) h4
    ext x
    simp [Local.pd]
  have h2 : eLpNorm (fun x => ∑ j, γ j (Local.pd j g x)) 8 volume ≤
      θ * ENNReal.ofReal s + ENNReal.ofReal ν * N := by
    let S : EuclideanSpace ℝ (Fin 4) → ℝ := (ball 0 1).indicator fun _ => s
    let T : EuclideanSpace ℝ (Fin 4) → ℝ := ν • fun x => ‖fderiv ℝ g x‖
    have h4 (x) : ‖∑ j, γ j (Local.pd j g x)‖ ≤ (S + T) x := by
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1
      · have h5 : S x = s := indicator_of_mem hx _
        exact (hD x).trans (le_of_eq (by rw [Pi.add_apply, h5]; rfl))
      · have h5 : S x = 0 := indicator_of_notMem hx _
        have h6 : 0 ≤ T x := mul_nonneg hν.le (norm_nonneg _)
        simp only [Local.pd_eq_zero_of_notMem fun h => hx (hgs h), map_zero, Finset.sum_const_zero,
          norm_zero, Pi.add_apply, h5, zero_add, h6]
    have h5 : eLpNorm S 8 volume ≤ θ * ENNReal.ofReal s := by
      refine eLpNorm_le_of_norm_le (fun x hx => indicator_of_notMem hx _) (fun x => ?_) 8
      refine (norm_indicator_le_norm_self _ _).trans (le_of_eq (Real.norm_of_nonneg hs))
    have h6 : eLpNorm T 8 volume = ENNReal.ofReal ν * N := by
      rw [eLpNorm_const_smul, eLpNorm_norm, Real.enorm_of_nonneg hν.le]
    rw [← h6]
    exact (eLpNorm_mono_real h4).trans ((eLpNorm_add_le
      (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
      (hc.norm.const_smul ν).aestronglyMeasurable (by norm_num)).trans (add_le_add h5 le_rfl))
  have h3 : N ≤ 4 * C * (θ * ENNReal.ofReal s + ENNReal.ofReal ν * N) := by
    refine h1.trans ((Finset.sum_le_sum fun j _ => (hC g hg hgc j).trans
      (mul_le_mul' le_rfl h2)).trans (le_of_eq ?_))
    simp
    ring
  have h4 : 4 * C * ν ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h5 : N.toReal ≤ 4 * C * (θ.toReal * s + ν * N.toReal) := by
    have h6 := ENNReal.toReal_mono (by finiteness) h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs,
      ENNReal.toReal_ofReal hν.le] at h6
  have h6 : N.toReal ≤ (8 * C * θ.toNNReal : ℝ≥0) * s := by
    have h7 : 4 * C * (ν * N.toReal) ≤ 1 / 2 * N.toReal := by
      rw [← mul_assoc]
      gcongr
    push_cast
    linarith
  rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h6

/-- The bound at the centre of the unit ball. -/
private theorem exists_norm_zero_le_of_gradient_unit (h : IsDiracSymbol γ) :
    ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧ ∀ (v : EuclideanSpace ℝ (Fin 4) → V) (m f : ℝ), ContDiff ℝ 1 v →
      0 ≤ f → (∀ y ∈ ball 0 1, ‖v y‖ ≤ m) →
      (∀ y ∈ ball 0 1, ‖∑ j, γ j (Local.pd j v y)‖ ≤ f + ν * ‖fderiv ℝ v y‖) →
      ‖v 0‖ ≤ m / 8 + C * (f + ∫ y in ball 0 1, ‖v y‖) := by
  obtain ⟨ν₁, C₁, hν₁, hC₁⟩ := h.exists_eLpNorm_fderiv_le
  obtain ⟨C₀, hC₀⟩ := h.exists_enorm_zero_le_of_fields
  obtain ⟨M, hM⟩ := exists_lintegral_kernel_mul_le
  obtain ⟨c, hc, hcut⟩ := exists_cutoff_ball
  obtain ⟨χ, hχ, h01, h1, hsupp, hcs, hχ'⟩ := hcut 1 one_pos
  set κ : ℝ := 4 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)
  set ν : ℝ := min ν₁ (min 1 (1 / (40 * C₀ * M * C₁ * c + 1)))
  have hν : 0 < ν := by positivity
  have hνν₁ : ν ≤ ν₁ := min_le_left _ _
  have hν1 : ν ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hνC : 40 * C₀ * M * C₁ * c * ν ≤ 1 := by
    have h2 : ν ≤ 1 / (40 * C₀ * M * C₁ * c + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  refine ⟨ν, C₀ * (κ + M * C₁ + 40 * c) + 1, hν, by positivity, fun v m f hv hf hvm hvf => ?_⟩
  set g : EuclideanSpace ℝ (Fin 4) → V := fun y => χ y • v y
  have hg : ContDiff ℝ 1 g := hχ.smul hv
  have hgs : tsupport g ⊆ ball 0 1 :=
    (closure_mono (Function.support_smul_subset_left χ v)).trans hsupp
  have hgc : HasCompactSupport g := hcs.smul_right
  have hg' (y) : fderiv ℝ g y = χ y • fderiv ℝ v y + (fderiv ℝ χ y).smulRight (v y) :=
    (((hχ.differentiable one_ne_zero) y).hasFDerivAt.smul
      ((hv.differentiable one_ne_zero) y).hasFDerivAt).fderiv
  have hm : 0 ≤ m := (norm_nonneg _).trans (hvm 0 (mem_ball_self one_pos))
  have hD : ∀ y ∈ ball 0 1, ‖∑ j, γ j (Local.pd j g y)‖ ≤
      f + ν * ‖fderiv ℝ g y‖ + 5 * (‖fderiv ℝ χ y‖ * ‖v y‖) := fun y hy => by
    have h2 : ∑ j, γ j (Local.pd j g y) = χ y • ∑ j, γ j (Local.pd j v y) +
        ∑ j, fderiv ℝ χ y (EuclideanSpace.single j 1) • γ j (v y) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Local.pd, hg', ← map_smul, ← map_smul, ← map_add]
      rfl
    have h3 : χ y * ‖fderiv ℝ v y‖ ≤ ‖fderiv ℝ g y‖ + ‖fderiv ℝ χ y‖ * ‖v y‖ := by
      have h4 : χ y • fderiv ℝ v y = fderiv ℝ g y - (fderiv ℝ χ y).smulRight (v y) := by
        rw [hg', add_sub_cancel_right]
      rw [← ContinuousLinearMap.norm_smulRight_apply, ← Real.norm_of_nonneg (h01 y).1, ← norm_smul,
        h4]
      exact norm_sub_le _ _
    have h4 (j) : ‖fderiv ℝ χ y (EuclideanSpace.single j 1) • γ j (v y)‖ ≤
        ‖fderiv ℝ χ y‖ * ‖v y‖ := by
      have h5 := (fderiv ℝ χ y).le_opNorm (EuclideanSpace.single j 1)
      rw [PiLp.norm_single, norm_one, mul_one] at h5
      rw [norm_smul, h.norm_map]
      gcongr
    have h5 : ‖χ y • ∑ j, γ j (Local.pd j v y)‖ ≤ f + ν * (χ y * ‖fderiv ℝ v y‖) := by
      rw [norm_smul, Real.norm_of_nonneg (h01 y).1]
      have := mul_le_mul_of_nonneg_left (hvf y hy) (h01 y).1
      nlinarith [(h01 y).2]
    have h6 : ‖∑ j, fderiv ℝ χ y (EuclideanSpace.single j 1) • γ j (v y)‖ ≤
        4 * (‖fderiv ℝ χ y‖ * ‖v y‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h4 j).trans (le_of_eq (by simp)))
    rw [h2]
    have h7 : 0 ≤ ‖fderiv ℝ χ y‖ * ‖v y‖ := by positivity
    have := norm_add_le (χ y • ∑ j, γ j (Local.pd j v y))
      (∑ j, fderiv ℝ χ y (EuclideanSpace.single j 1) • γ j (v y))
    nlinarith [mul_le_mul_of_nonneg_left h3 hν.le]
  have hN : eLpNorm (fderiv ℝ g) 8 volume ≤ C₁ * ENNReal.ofReal (f + 5 * (c * m)) := by
    refine hC₁ g hg hgs _ (by positivity) fun y => ?_
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1
    · have h2 := hD y hy
      have h3 : ‖fderiv ℝ χ y‖ * ‖v y‖ ≤ c * m := by
        have := hχ' y
        rw [div_one] at this
        have := hvm y hy
        gcongr
      have h4 : ν * ‖fderiv ℝ g y‖ ≤ ν₁ * ‖fderiv ℝ g y‖ := by gcongr
      linarith
    · simp only [Local.pd_eq_zero_of_notMem fun h => hy (hgs h), map_zero, Finset.sum_const_zero,
        norm_zero]
      positivity
  set J : ℝ := ∫ y in ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ‖v y‖
  have hvi : IntegrableOn v (ball 0 1) :=
    (hv.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hJ : 0 ≤ J := integral_nonneg fun y => norm_nonneg _
  have h0 : g 0 = v 0 := by
    show χ 0 • v 0 = v 0
    rw [h1 0 (by simp), one_smul]
  have key := hC₀ (fun j _ => EuclideanSpace.single j 1) 0 g (fun j => contDiff_const) hg hgc
    (fun j y _ => by simp) fun j y _ => by simp
  have hptw (y : EuclideanSpace ℝ (Fin 4)) : ‖y‖ₑ ^ (-3 : ℝ) *
      (‖∑ j, γ j (fderiv ℝ g y (EuclideanSpace.single j 1))‖ₑ + (0 : ℝ≥0) * ‖g y‖ₑ) ≤
      (ball 0 1).indicator (fun y => ‖y‖ₑ ^ (-3 : ℝ) * ENNReal.ofReal f +
        ‖y‖ₑ ^ (-3 : ℝ) * (ENNReal.ofReal ν * ‖fderiv ℝ g y‖ₑ) +
          ENNReal.ofReal (40 * c) * ‖v y‖ₑ) y := by
    rw [ENNReal.coe_zero, zero_mul, add_zero]
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1
    · rw [indicator_of_mem hy]
      set t : ℝ := 5 * (‖fderiv ℝ χ y‖ * ‖v y‖)
      have h2 : ‖∑ j, γ j (fderiv ℝ g y (EuclideanSpace.single j 1))‖ₑ ≤
          ENNReal.ofReal f + ENNReal.ofReal ν * ‖fderiv ℝ g y‖ₑ + ENNReal.ofReal t := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hν.le,
          ← ENNReal.ofReal_add hf (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hD y hy)
      have h3 : ‖y‖ₑ ^ (-3 : ℝ) * ENNReal.ofReal t ≤ ENNReal.ofReal (40 * c) * ‖v y‖ₑ := by
        by_cases hy2 : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2)
        · have h4 : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds hy2] with z hz using h1 z hz
          have h5 : t = 0 := by simp [t, h4.fderiv_eq]
          rw [h5, ENNReal.ofReal_zero, mul_zero]
          exact zero_le
        · have hy3 : 1 / 2 ≤ ‖y‖ := by
            rw [mem_ball_zero_iff] at hy2
            exact not_lt.1 hy2
          have hy0 : 0 < ‖y‖ := by linarith
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy0, ← ENNReal.ofReal_mul (by positivity),
            ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h11 : ‖y‖ ^ (-3 : ℝ) ≤ 8 := by
            rw [Real.rpow_neg hy0.le]
            norm_cast
            rw [inv_le_comm₀ (by positivity) (by positivity)]
            calc (8 : ℝ)⁻¹ = (1 / 2) ^ 3 := by norm_num
              _ ≤ ‖y‖ ^ 3 := by gcongr
          have h12 : t ≤ 5 * (c * ‖v y‖) := by
            have := hχ' y
            rw [div_one] at this
            simp only [t]
            gcongr
          calc ‖y‖ ^ (-3 : ℝ) * t ≤ 8 * (5 * (c * ‖v y‖)) := by gcongr
            _ = 40 * c * ‖v y‖ := by ring
      refine (mul_le_mul' le_rfl h2).trans ?_
      rw [mul_add, mul_add]
      gcongr
    · have hyw : y ∉ tsupport g := fun h => hy (hgs h)
      simp [fderiv_of_notMem_tsupport ℝ hyw]
  have hfin : ∫⁻ y, ‖y‖ₑ ^ (-3 : ℝ) *
      (‖∑ j, γ j (fderiv ℝ g y (EuclideanSpace.single j 1))‖ₑ + (0 : ℝ≥0) * ‖g y‖ₑ) ≤
      ENNReal.ofReal (κ * f + ν * (M * (C₁ * (f + 5 * (c * m)))) + 40 * c * J) := by
    have hmg : Measurable fun y => ‖fderiv ℝ g y‖ₑ :=
      (hg.continuous_fderiv one_ne_zero).enorm.measurable
    have hmv : Measurable fun y => ‖v y‖ₑ := hv.continuous.enorm.measurable
    have hN' : ∫⁻ y in ball 0 1, ‖y‖ₑ ^ (-3 : ℝ) * ‖fderiv ℝ g y‖ₑ ≤
        M * (C₁ * ENNReal.ofReal (f + 5 * (c * m))) := by
      refine (hM _ hmg).trans (mul_le_mul' le_rfl (le_of_eq_of_le ?_ hN))
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)]
      simp
    refine (lintegral_mono hptw).trans ?_
    rw [lintegral_indicator measurableSet_ball, lintegral_add_right _ (hmv.const_mul _),
      lintegral_add_right _ (by fun_prop), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_enorm_rpow_neg_three one_pos,
      ← ofReal_integral_norm_eq_lintegral_enorm hvi]
    simp only [mul_left_comm _ (ENNReal.ofReal ν)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hN')) le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal (p := M), ← ENNReal.ofReal_coe_nnreal (p := C₁),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), mul_one]
  have hreal : ‖v 0‖ ≤ C₀ * (κ * f + ν * (M * (C₁ * (f + 5 * (c * m)))) + 40 * c * J) := by
    have h2 := key.trans (mul_le_mul' le_rfl hfin)
    rw [h0, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C₀)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have h2 : 5 * (C₀ * M * C₁ * c * ν) * m ≤ m / 8 := by nlinarith
  have h3 : ν * (C₀ * M * C₁ * f) ≤ C₀ * M * C₁ * f := mul_le_of_le_one_left (by positivity) hν1
  have h4 : 0 ≤ C₀ * (κ + M * C₁) * J := by positivity
  have h5 : 0 ≤ C₀ * (40 * c) * f := by positivity
  calc ‖v 0‖ ≤ _ := hreal
    _ = C₀ * κ * f + ν * (C₀ * M * C₁ * f) + 5 * (C₀ * M * C₁ * c * ν) * m +
        C₀ * (40 * c) * J := by ring
    _ ≤ _ := by nlinarith

/-- **The value at the centre of a ball** if the operator is bounded up to a small multiple of the
derivative. -/
theorem IsDiracSymbol.exists_norm_zero_le_of_gradient (h : IsDiracSymbol γ) :
    ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧ ∀ (v : EuclideanSpace ℝ (Fin 4) → V) (r m f : ℝ), ContDiff ℝ 1 v →
      0 < r → 0 ≤ f → (∀ y ∈ ball 0 r, ‖v y‖ ≤ m) →
      (∀ y ∈ ball 0 r, ‖∑ j, γ j (fderiv ℝ v y (EuclideanSpace.single j 1))‖ ≤
        f + ν * ‖fderiv ℝ v y‖) →
      ‖v 0‖ ≤ m / 8 + C * (r * f + (r ^ 4)⁻¹ * ∫ y in ball 0 r, ‖v y‖) := by
  obtain ⟨ν, C, hν, hC, hu⟩ := exists_norm_zero_le_of_gradient_unit h
  refine ⟨ν, C, hν, hC, fun v r m f hv hr hf hvm hvf => ?_⟩
  have hmem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, r • y ∈ ball 0 r := fun y hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hy
  have hd (y) : fderiv ℝ (fun y => v (r • y)) y = r • fderiv ℝ v (r • y) := fderiv_comp_smul r
  have key := hu (fun y => v (r • y)) m (r * f) (hv.comp (contDiff_const_smul r)) (by positivity)
    (fun y hy => hvm _ (hmem y hy)) fun y hy => by
      have h1 : ∑ j, γ j (Local.pd j (fun y => v (r • y)) y) =
          r • ∑ j, γ j (fderiv ℝ v (r • y) (EuclideanSpace.single j 1)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Local.pd, hd, ← map_smul]
        rfl
      rw [h1, hd, norm_smul, norm_smul, Real.norm_of_nonneg hr.le]
      have := mul_le_mul_of_nonneg_left (hvf _ (hmem y hy)) hr.le
      linarith
  have h2 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 4)))
    (fun y => ‖v y‖) (ball 0 1) hr
  rw [finrank_euclideanSpace_fin, smul_unitBall_of_pos hr, smul_eq_mul] at h2
  rwa [h2, smul_zero] at key

/-- The same bound for an operator with variable coefficients. -/
theorem IsDiracSymbol.exists_norm_centre_le_of_gradient (h : IsDiracSymbol γ) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) : ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧
    ∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (v : EuclideanSpace ℝ (Fin 4) → V) (x : EuclideanSpace ℝ (Fin 4)) (r Λ : ℝ), 0 < r →
      (∀ j, ContDiff ℝ 1 (X j)) → ContDiff ℝ 1 v → (∀ j, ∀ y ∈ ball x r, ‖fderiv ℝ (X j) y‖ ≤ Λ) →
      Λ * r ≤ ν → (∀ y : EuclideanSpace ℝ (Fin 4), c * ‖y‖ ≤ ‖∑ j, y j • X j x‖ ∧
        ‖∑ j, y j • X j x‖ ≤ c⁻¹ * ‖y‖) →
      ∀ m f : ℝ, 0 ≤ f → (∀ y ∈ ball x r, ‖v y‖ ≤ m) →
      (∀ y ∈ ball x r, ‖∑ j, γ j (fderiv ℝ v y (X j y))‖ ≤ f + ν * ‖fderiv ℝ v y‖) →
      ‖v x‖ ≤ m / 8 + C * (r * f + (r ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖) := by
  obtain ⟨ν, C, hν, hC, hu⟩ := h.exists_norm_zero_le_of_gradient
  refine ⟨c * ν / 5, C * (c ^ 8)⁻¹, by positivity, by positivity,
    fun X v x r Λ hr hX hv hΛ hΛr hbd m f hf hvm hvf => ?_⟩
  obtain ⟨L, hLX, hL⟩ := exists_equiv_apply_single hc fun y => (hbd y).1
  replace hbd (y) : c * ‖y‖ ≤ ‖L y‖ ∧ ‖L y‖ ≤ c⁻¹ * ‖y‖ := hL y ▸ hbd y
  have hmaps : ∀ y ∈ ball 0 (c * r), x + L y ∈ ball x r := fun y hy => by
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact (hbd y).2.trans_lt ((inv_mul_lt_iff₀ hc).2 hy)
  have hv' (y) : fderiv ℝ (fun y => v (x + L y)) y = fderiv ℝ v (x + L y) ∘L
      (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    (((hv.differentiable one_ne_zero) _).hasFDerivAt.comp y (L.hasFDerivAt.const_add x)).fderiv
  have hd (y) : c * ‖fderiv ℝ v (x + L y)‖ ≤ ‖fderiv ℝ (fun y => v (x + L y)) y‖ := by
    rw [← le_inv_mul_iff₀ hc]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have h1 : fderiv ℝ v (x + L y) w = fderiv ℝ (fun y => v (x + L y)) y (L.symm w) := by
      rw [hv', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply]
    have h2 : ‖L.symm w‖ ≤ c⁻¹ * ‖w‖ := by
      have h3 := (hbd (L.symm w)).1
      rw [L.apply_symm_apply] at h3
      rwa [le_inv_mul_iff₀ hc]
    rw [h1, mul_comm c⁻¹, mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have key := hu (fun y => v (x + L y)) (c * r) m f (hv.comp (contDiff_const.add L.contDiff))
    (by positivity) hf (fun y hy => hvm _ (hmaps y hy)) fun y hy => by
      have hy' := hmaps y hy
      set z := x + L y
      have h1 : ∑ j, γ j (fderiv ℝ (fun y => v (x + L y)) y (EuclideanSpace.single j 1)) =
          ∑ j, γ j (fderiv ℝ v z (X j z)) - ∑ j, γ j (fderiv ℝ v z (X j z - X j x)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hv', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hLX, ← map_sub,
          ← map_sub, sub_sub_cancel]
      have h2 (j) : ‖γ j (fderiv ℝ v z (X j z - X j x))‖ ≤ c * ν / 5 * ‖fderiv ℝ v z‖ := by
        rw [h.norm_map, mul_comm]
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_
          (norm_nonneg _))
        refine ((convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := X j)
          (fun z _ => ((hX j).differentiable one_ne_zero) z) (fun z hz => hΛ j z hz)
          (mem_ball_self hr) hy').trans ?_
        have h3 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ j z hy')
        exact (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hy').le h3).trans hΛr
      have h3 : ‖∑ j, γ j (fderiv ℝ v z (X j z - X j x))‖ ≤ 4 * (c * ν / 5 * ‖fderiv ℝ v z‖) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq (by simp)))
      rw [h1]
      refine (norm_sub_le _ _).trans ((add_le_add (hvf z hy') h3).trans ?_)
      have h4 := mul_le_mul_of_nonneg_left (hd y) hν.le
      linarith
  rw [map_zero, add_zero] at key
  refine key.trans ?_
  have h5 := setIntegral_norm_add_apply_le hv.continuous hc hbd x r
  have h6 : c * r ≤ (c ^ 8)⁻¹ * r := by
    have : 1 ≤ (c ^ 8)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hc.le hc1)
    nlinarith
  have h7 : ((c * r) ^ 4)⁻¹ * ((c ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖) =
      (c ^ 8)⁻¹ * ((r ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖) := by
    field_simp
  rw [mul_assoc C, mul_add (c ^ 8)⁻¹, ← h7, ← mul_assoc _ r]
  gcongr

/-- **The interior bound for the quadratic inequality** with a small multiple of the derivative. -/
theorem IsDiracSymbol.exists_norm_le_of_small_of_gradient (h : IsDiracSymbol γ) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) : ∃ ν : ℝ, 0 < ν ∧ ∀ (Λ : ℝ≥0) (R B δ : ℝ), 0 < R → R ≤ 1 →
      0 ≤ B → 0 < δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (v : EuclideanSpace ℝ (Fin 4) → V) (a : EuclideanSpace ℝ (Fin 4)),
      IsFieldBound c Λ X (ball a R) → ContDiff ℝ 1 v →
      (∀ x ∈ ball a R, ‖∑ j, γ j (fderiv ℝ v x (X j x))‖ ≤
        B * (1 + ‖v x‖ + ‖v x‖ ^ 2) + ν * ‖fderiv ℝ v x‖) →
      ∫ y in ball a R, ‖v y‖ ^ 4 ≤ ε → ∀ x ∈ closedBall a (R / 2), ‖v x‖ ≤ δ := by
  obtain ⟨ν, C, hν, hC0, hC⟩ := h.exists_norm_centre_le_of_gradient hc hc1
  refine ⟨ν, hν, fun Λ R B δ hR _ hB hδ => ?_⟩
  have hΛ : 0 < (Λ : ℝ) + 1 := by positivity
  obtain ⟨ε, hε, H⟩ := exists_norm_le_of_centre (F := V) hC0 hR (div_pos hν hΛ) hB hδ
  refine ⟨ε, hε, fun X v a hX hv hvf => H v a hv.continuous fun x r m hr hrν hsub hm hvm => ?_⟩
  have hx := hsub (mem_ball_self hr)
  rw [le_div_iff₀ hΛ] at hrν
  refine (hC X v x r Λ hr hX.contDiff hv (fun j y hy => hX.norm_fderiv_le j y (hsub hy))
    (by nlinarith) (fun y => ⟨hX.le_norm_sum x hx y, hX.norm_sum_le x hx y⟩) m
    (B * (1 + m + m ^ 2)) (by positivity) hvm fun y hy =>
      (hvf y (hsub hy)).trans (by have := hvm y hy; gcongr)).trans ?_
  gcongr
  exact le_add_of_nonneg_right hm

end FurtherProofs.PropertyP
