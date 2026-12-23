/-
A vector field along a surface in the dual of a vector space, from oscillatory integrals.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Localisation on a surface in the dual of a vector space

Let `y` be an injective immersion of a strip into the dual of a vector space `V`, `W` a vector field
along it and `m` a function.  If the distribution `m - div W` on the image vanishes, so if its
integrals against the functions `cos (v + r)` vanish for all `v` in `V`, then `W` is tangent to the
surface.

By Fourier inversion the integral vanishes for all test functions of finitely many coordinates.  For
a coordinate `v` that vanishes at a point to the second order, the product of `v` and a bump
function of radius `ε` localises the value of `W` at the point.

## Main results

* `FurtherProofs.MonopoleKnot.integral_comp_add_fderiv_eq_zero`: test functions.
* `FurtherProofs.MonopoleKnot.exists_forall_eq_fderiv`: the vector field is tangent.
-/

open scoped ContDiff Topology SchwartzMap FourierTransform RealInnerProductSpace LineDeriv
open MeasureTheory Set Filter Real

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A test function and its derivative as oscillatory integrals. -/
theorem exists_fourier_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {B : E → ℝ} (hB : ContDiff ℝ ∞ B)
    (hBc : HasCompactSupport B) : ∃ g : E → ℂ, Continuous g ∧ Integrable g ∧
      Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) ∧ ∀ (a : ℝ) (x w : E),
        ((a * B x + fderiv ℝ B x w : ℝ) : ℂ) =
          ∫ ξ, Complex.exp ((2 * π * ⟪ξ, x⟫ : ℝ) * Complex.I) *
            ((a + (2 * π * ⟪ξ, w⟫ : ℝ) * Complex.I) * g ξ) := by
  set b : 𝓢(E, ℂ) := (hBc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hB)
  set g : 𝓢(E, ℂ) := 𝓕 b with hg
  refine ⟨g, g.continuous, g.integrable, by simpa using g.integrable_pow_mul volume 1,
    fun a x w => ?_⟩
  have h1 : (a * B x + fderiv ℝ B x w : ℂ) = ((a : ℂ) • b + ∂_{w} b) x := by
    have h3 : fderiv ℝ (fun y => (B y : ℂ)) x w = fderiv ℝ B x w := by
      have h4 := (Complex.ofRealCLM.hasFDerivAt.comp x (hB.differentiable (by simp) x).hasFDerivAt)
      exact congrArg (· w) h4.fderiv
    simp only [add_apply, smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact (congrArg (_ + ·) h3).symm
  have h2 : (𝓕⁻ (𝓕 ((a : ℂ) • b + ∂_{w} b) : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) x =
      ((a : ℂ) • b + ∂_{w} b) x := by rw [FourierTransform.fourierInv_fourier_eq]
  have h4 : (inner ℝ · w : E → ℝ).HasTemperateGrowth := by fun_prop
  push_cast
  rw [h1, ← h2, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', FourierTransform.fourier_add,
    FourierTransform.fourier_smul, SchwartzMap.fourier_lineDerivOp_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp [h4, ← hg]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Test functions.**  The distribution with vanishing characteristic function vanishes. -/
theorem integral_comp_add_fderiv_eq_zero {y W : V →ₗ[ℝ] ℝ × ℝ → ℝ} {m : ℝ × ℝ → ℝ}
    {μ : Measure (ℝ × ℝ)} [SFinite μ] (hy : ∀ v, Continuous (y v)) (hW : ∀ v, Continuous (W v))
    (hm : Continuous m) (hWi : ∀ v, Integrable (W v) μ) (hmi : Integrable m μ)
    (h : ∀ v r, ∫ p, m p * cos (y v p + r) - W v p * sin (y v p + r) ∂μ = 0)
    {ι : Type*} [Fintype ι] (v : ι → V) {B : EuclideanSpace ℝ ι → ℝ} (hB : ContDiff ℝ ∞ B)
    (hBc : HasCompactSupport B) : ∫ p, m p * B (.toLp 2 fun j => y (v j) p) +
      fderiv ℝ B (.toLp 2 fun j => y (v j) p) (.toLp 2 fun j => W (v j) p) ∂μ = 0 := by
  obtain ⟨g, hg, hgi, hgi', hBg⟩ := exists_fourier_eq hB hBc
  set Y : ℝ × ℝ → EuclideanSpace ℝ ι := fun p => .toLp 2 fun j => y (v j) p
  set U : ℝ × ℝ → EuclideanSpace ℝ ι := fun p => .toLp 2 fun j => W (v j) p
  have hY : Continuous Y := by fun_prop
  have hU : Continuous U := by fun_prop
  have hUi : Integrable U μ := Integrable.of_eval_piLp fun j => hWi (v j)
  refine Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal]
  simp only [hBg]
  rw [integral_integral_swap]
  · simp only [← mul_assoc, integral_mul_const]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ξ => mul_eq_zero_of_left ?_ _)
    set u := ∑ j, (2 * π * ξ j) • v j
    have hyu (y : V →ₗ[ℝ] ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
        2 * π * ⟪ξ, (.toLp 2 fun j => y (v j) p : EuclideanSpace ℝ ι)⟫ = y u p := by
      simp only [u, PiLp.inner_apply, Finset.mul_sum, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
      ring
    simp only [hyu]
    have h1 (r : ℝ) : Integrable (fun p => m p * cos (y u p + r) - W u p * sin (y u p + r)) μ := by
      refine (hmi.norm.add (hWi u).norm).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun p => (norm_sub_le _ _).trans (add_le_add ?_ ?_))
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
    have h2 (p : ℝ × ℝ) : Complex.exp (y u p * Complex.I) * (m p + W u p * Complex.I) =
        (m p * cos (y u p + 0) - W u p * sin (y u p + 0) : ℝ) +
          (m p * cos (y u p + -(π / 2)) - W u p * sin (y u p + -(π / 2)) : ℝ) * Complex.I := by
      rw [← sub_eq_add_neg, cos_sub_pi_div_two, sin_sub_pi_div_two, Complex.exp_mul_I]
      push_cast
      simp only [add_zero]
      linear_combination Complex.sin (y u p) * W u p * Complex.I_sq
    simp only [h2]
    rw [integral_add (h1 0).ofReal ((h1 _).ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, h, h]
    simp
  · have h1 := (hmi.norm.mul_prod hgi.norm).add ((hUi.norm.mul_prod hgi').const_mul (2 * π))
    refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
    have h2 : ‖(m p.1 : ℂ) + (2 * π * ⟪p.2, U p.1⟫ : ℝ) * Complex.I‖ ≤
        ‖m p.1‖ + 2 * π * (‖U p.1‖ * ‖p.2‖) := by
      refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul,
        norm_of_nonneg two_pi_pos.le, mul_comm ‖U p.1‖]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) two_pi_pos.le
    simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg (g p.2))).trans_eq ?_
    simp only [Pi.add_apply]
    ring

/-- Finitely many of the functions are away from zero outside a point. -/
theorem exists_finset_le_abs {y : V →ₗ[ℝ] ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hy : ∀ v, ContDiff ℝ ∞ (y v)) (h0 : ∀ v, y v p₀ = 0)
    (hinj : ∀ p ∈ univ ×ˢ K, (∀ v, y v p = 0) → p = p₀)
    (hends : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → ∃ z : V → ℝ → ℝ,
      (∀ v, TendstoUniformlyOn (fun t α => y v (t, α)) (z v) l K) ∧ ∀ α ∈ K, ∃ v, z v α ≠ 0)
    (himm : ∀ p : ℝ × ℝ, (∀ v, fderiv ℝ (y v) p₀ p = 0) → p = 0) :
    ∃ (J : Finset V) (c : ℝ), 0 < c ∧ ∀ p ∈ univ ×ˢ K, (∀ v ∈ J, |y v p| < c * min ‖p - p₀‖ 1) →
      p = p₀ := by
  classical
  by_contra! H
  -- a net of points where the functions are small
  choose p hpK hp hp0 using fun x : Finset V × ℕ => H x.1 (1 / (x.2 + 1)) (by positivity)
  set F : Ultrafilter (Finset V × ℕ) := Ultrafilter.of atTop
  have hF : (F : Filter (Finset V × ℕ)) ≤ atTop := Ultrafilter.of_le atTop
  have hr (x : Finset V × ℕ) : 0 < min ‖p x - p₀‖ 1 :=
    lt_min (norm_pos_iff.2 (sub_ne_zero.2 (hp0 x))) one_pos
  have hsm (v : V) : Tendsto (fun x => (min ‖p x - p₀‖ 1)⁻¹ * |y v (p x)|) F (𝓝 0) := by
    refine Tendsto.mono_left ?_ hF
    have h1 : Tendsto (fun x : Finset V × ℕ => 1 / ((x.2 : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (by
        rw [← prod_atTop_atTop_eq]
        exact tendsto_snd)
    refine squeeze_zero' (Eventually.of_forall fun x => by have := hr x; positivity) ?_ h1
    filter_upwards [eventually_ge_atTop ({v}, 0)] with x hx
    have h2 := hp x v (hx.1 (Finset.mem_singleton_self v))
    rw [inv_mul_le_iff₀ (hr x), mul_comm]
    exact h2.le
  have hlim (v : V) : Tendsto (fun x => y v (p x)) F (𝓝 0) := by
    refine squeeze_zero_norm (fun x => ?_) (hsm v)
    rw [norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ (hr x)).2 (min_le_right _ _))
  obtain ⟨α, hα, hα'⟩ := hK.ultrafilter_le_nhds (F.map fun x => (p x).2)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun x => (hpK x).2)))
  by_cases hc : ∃ t, Tendsto (fun x => (p x).1) F (𝓝 t)
  · -- the points converge, so the limit is the centre
    obtain ⟨t, ht⟩ := hc
    have hP : Tendsto p F (𝓝 p₀) := by
      have h1 : Tendsto p F (𝓝 (t, α)) := ht.prodMk_nhds hα'
      rwa [← hinj (t, α) ⟨mem_univ t, hα⟩ fun v =>
        tendsto_nhds_unique (((hy v).continuous.tendsto _).comp h1) (hlim v)]
    -- the direction from the centre
    obtain ⟨q, hq, hq'⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).ultrafilter_le_nhds
      (F.map fun x => ‖p x - p₀‖⁻¹ • (p x - p₀)) (le_principal_iff.2 (mem_map.2
        (Eventually.of_forall fun x => by
          simp [norm_smul, norm_ne_zero_iff.2 (sub_ne_zero.2 (hp0 x))])))
    refine one_ne_zero (α := ℝ) ?_
    rw [← mem_sphere_zero_iff_norm.1 hq, himm q fun v => ?_, norm_zero]
    have h1 := ((hasFDerivAt_iff_tendsto.1 ((hy v).differentiable (by simp) p₀).hasFDerivAt).comp
      hP).add (hsm v)
    rw [add_zero] at h1
    refine tendsto_nhds_unique (((fderiv ℝ (y v) p₀).continuous.tendsto q).comp hq')
      (squeeze_zero_norm (fun x => ?_) h1)
    have h2 : ‖fderiv ℝ (y v) p₀ (p x - p₀)‖ ≤
        ‖y v (p x) - y v p₀ - fderiv ℝ (y v) p₀ (p x - p₀)‖ + |y v (p x)| := by
      rw [h0, sub_zero, ← norm_eq_abs, add_comm]
      exact norm_le_norm_add_norm_sub _ _
    simp only [Function.comp_apply, map_smul, norm_smul, norm_inv, norm_norm]
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (norm_nonneg _))).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (inv_anti₀ (hr x) (min_le_left _ _))
      (abs_nonneg _))
  · -- the points leave all compact sets
    have h1 : ∃ l : Filter ℝ, (l = atBot ∨ l = atTop) ∧ Tendsto (fun x => (p x).1) F l := by
      have h2 : ((F.map fun x => (p x).1 : Ultrafilter ℝ) : Filter ℝ) ≤ cocompact ℝ :=
        hasBasis_cocompact.ge_iff.2 fun C hC => Ultrafilter.compl_mem_iff_notMem.2 fun h =>
          hc ((hC.ultrafilter_le_nhds _ (le_principal_iff.2 h)).imp fun t ht => ht.2)
      rw [cocompact_eq_atBot_atTop, Ultrafilter.le_sup_iff] at h2
      exact h2.elim (fun h => ⟨_, Or.inl rfl, h⟩) fun h => ⟨_, Or.inr rfl, h⟩
    obtain ⟨l, hl, ht⟩ := h1
    obtain ⟨z, hz, hz'⟩ := hends l hl
    obtain ⟨v, hv⟩ := hz' α hα
    have hu : TendstoUniformlyOn (fun x α => y v ((p x).1, α)) (z v) F K := fun u hu =>
      ht.eventually (hz v u hu)
    exact hv (tendsto_nhds_unique (hu.tendsto_comp (hu.continuousOn (Frequently.of_forall fun x =>
      ((hy v).continuous.comp (by fun_prop)).continuousOn) α hα) (tendsto_nhdsWithin_iff.2
        ⟨hα', Eventually.of_forall fun x => (hpK x).2⟩)) (hlim v))

/-- **Localisation at a point** where a function vanishes to the second order. -/
theorem eq_zero_of_fderiv_eq_zero {y W : V →ₗ[ℝ] ℝ × ℝ → ℝ} {m : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ}
    {K : Set ℝ} (hK : IsCompact K) (hK' : K ∈ 𝓝 p₀.2) (hy : ∀ v, ContDiff ℝ ∞ (y v))
    (hW : ∀ v, Continuous (W v)) (hm : Continuous m) (hWi : ∀ v, IntegrableOn (W v) (univ ×ˢ K))
    (hmi : IntegrableOn m (univ ×ˢ K))
    (h : ∀ v r, ∫ p in univ ×ˢ K, m p * cos (y v p + r) - W v p * sin (y v p + r) = 0)
    (h0 : ∀ v, y v p₀ = 0) (hinj : ∀ p ∈ univ ×ˢ K, (∀ v, y v p = 0) → p = p₀)
    (hends : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → ∃ z : V → ℝ → ℝ,
      (∀ v, TendstoUniformlyOn (fun t α => y v (t, α)) (z v) l K) ∧ ∀ α ∈ K, ∃ v, z v α ≠ 0)
    (himm : ∀ p : ℝ × ℝ, (∀ v, fderiv ℝ (y v) p₀ p = 0) → p = 0) {v₀ : V}
    (hv₀ : fderiv ℝ (y v₀) p₀ = 0) : W v₀ p₀ = 0 := by
  classical
  obtain ⟨J, c, hc, hJ⟩ := exists_finset_le_abs hK hy h0 hinj hends himm
  set ι := {v // v ∈ insert v₀ J}
  set i₀ : ι := ⟨v₀, Finset.mem_insert_self v₀ J⟩
  -- the test function
  set η : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨1, 2, one_pos, one_lt_two⟩
  have hi : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ ι => x i₀ := by fun_prop
  set B : EuclideanSpace ℝ ι → ℝ := fun x => x i₀ * η x
  have hη : ContDiff ℝ ∞ η := η.contDiff
  have hB : ContDiff ℝ ∞ B := hi.mul hη
  have hBs : tsupport B ⊆ Metric.closedBall 0 2 := (tsupport_mul_subset_right).trans
    η.tsupport_eq.subset
  have hBc : HasCompactSupport B := (isCompact_closedBall 0 2).of_isClosed_subset
    (isClosed_tsupport B) hBs
  set Y : ℝ × ℝ → EuclideanSpace ℝ ι := fun p => .toLp 2 fun j => y j p
  set U : ℝ × ℝ → EuclideanSpace ℝ ι := fun p => .toLp 2 fun j => W j p
  have hY : Continuous Y := by fun_prop
  have hU : Continuous U := by fun_prop
  set f : ℝ → ℝ × ℝ → ℝ := fun ε p => ε * (m p * B (ε⁻¹ • Y p)) + fderiv ℝ B (ε⁻¹ • Y p) (U p)
  -- the identity for the test function at the scale `ε`
  have h1 {ε : ℝ} (hε : 0 < ε) : ∫ p in univ ×ˢ K, f ε p = 0 := by
    have h2 := integral_comp_add_fderiv_eq_zero (fun v => (hy v).continuous) hW hm hWi hmi h
      (fun j : ι => ε⁻¹ • (j : V)) hB hBc
    have h3 (y : V →ₗ[ℝ] ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
        (.toLp 2 fun j : ι => y (ε⁻¹ • (j : V)) p : EuclideanSpace ℝ ι) =
          ε⁻¹ • .toLp 2 fun j : ι => y j p := by
      ext j
      simp
    simp only [h3] at h2
    rw [← mul_zero ε, ← h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [f, Y, U, map_smul, smul_eq_mul, mul_add, mul_inv_cancel_left₀ hε.ne']
  -- its support
  set D := Metric.closedBall (0 : ℝ × ℝ) (2 / c)
  have h2 {ε : ℝ} (hε : 0 < ε) (hεc : 2 * ε < c) {q : ℝ × ℝ} (hq : q ∉ D)
      (hqK : p₀ + ε • q ∈ univ ×ˢ K) : f ε (p₀ + ε • q) = 0 := by
    have hq' : 2 < c * ‖q‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ hc] at hq
      linarith
    have h3 : ε⁻¹ • Y (p₀ + ε • q) ∉ tsupport B := fun h3 => by
      have h4 := hBs h3
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_of_nonneg hε.le,
        inv_mul_le_iff₀ hε] at h4
      have h5 := hJ _ hqK fun v hv => ((PiLp.norm_apply_le (Y (p₀ + ε • q))
        (⟨v, Finset.mem_insert_of_mem hv⟩ : ι)).trans h4).trans_lt ?_
      · have h6 : q = 0 := by simpa [hε.ne'] using h5
        simp [h6] at hq'
        linarith
      · rw [add_sub_cancel_left, norm_smul, norm_of_nonneg hε.le, mul_min_of_nonneg _ _ hc.le,
          lt_min_iff]
        constructor <;> nlinarith
    simp [f, image_eq_zero_of_notMem_tsupport h3, fderiv_of_notMem_tsupport ℝ h3]
  have h3 {ε : ℝ} (hε : 0 < ε) (hεc : 2 * ε < c) :
      ∫ q in D, indicator (univ ×ˢ K) (f ε) (p₀ + ε • q) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_,
      Measure.integral_comp_smul volume (fun q => indicator (univ ×ˢ K) (f ε) (p₀ + q)) ε,
      integral_add_left_eq_self, integral_indicator (MeasurableSet.univ.prod hK.measurableSet),
      h1 hε, smul_zero]
    exact indicator_apply_eq_zero.2 fun h => h2 hε hεc hq h
  -- the limit
  set L : ℝ × ℝ → EuclideanSpace ℝ ι := fun q => .toLp 2 fun j => fderiv ℝ (y j) p₀ q
  have h4 : Tendsto (fun ε => ∫ q in D, indicator (univ ×ˢ K) (f ε) (p₀ + ε • q)) (𝓝[>] 0)
      (𝓝 (∫ q in D, fderiv ℝ B (L q) (U p₀))) := by
    have hB' := hB.continuous_fderiv (by simp)
    have hf (ε : ℝ) : Continuous (f ε) :=
      (continuous_const.mul (hm.mul (hB.continuous.comp (hY.fun_const_smul ε⁻¹)))).add
        ((hB'.comp (hY.fun_const_smul ε⁻¹)).clm_apply hU)
    obtain ⟨M, hM⟩ : ∃ M, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ q ∈ D, ‖f ε (p₀ + ε • q)‖ ≤ M := by
      obtain ⟨C₁, h₁⟩ := (isCompact_closedBall p₀ (2 / c)).exists_bound_of_continuousOn
        hm.continuousOn
      obtain ⟨C₂, h₂⟩ := (isCompact_closedBall p₀ (2 / c)).exists_bound_of_continuousOn
        hU.continuousOn
      obtain ⟨C₃, h₃⟩ := hBc.exists_bound_of_continuous hB.continuous
      obtain ⟨C₄, h₄⟩ := (hBc.fderiv ℝ).exists_bound_of_continuous hB'
      refine ⟨1 * (C₁ * C₃) + C₄ * C₂, fun ε hε q hq => ?_⟩
      have hp : p₀ + ε • q ∈ Metric.closedBall p₀ (2 / c) := by
        rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, norm_of_nonneg hε.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg q) hε.2.le).trans (mem_closedBall_zero_iff.1 hq)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul]
        exact mul_le_mul (by rw [norm_of_nonneg hε.1.le]; exact hε.2.le) (mul_le_mul (h₁ _ hp)
          (h₃ _) (norm_nonneg _) ((norm_nonneg _).trans (h₁ _ hp))) (by positivity) zero_le_one
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h₄ _) (h₂ _ hp) (norm_nonneg _)
          ((norm_nonneg _).trans (h₄ 0)))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)) (ae_of_all _ fun q => ?_)
    · exact Eventually.of_forall fun ε => (((hf ε).stronglyMeasurable.indicator
        (MeasurableSet.univ.prod hK.measurableSet)).comp_measurable
          (by fun_prop)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      exact ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet fun q hq =>
        (norm_indicator_le_norm_self _ _).trans (hM ε hε q hq)
    have h5 : Tendsto (fun ε : ℝ => p₀ + ε • q) (𝓝[>] 0) (𝓝 p₀) := by
      have h6 : Continuous fun ε : ℝ => p₀ + ε • q := by fun_prop
      simpa using (h6.tendsto 0).mono_left nhdsWithin_le_nhds
    have h6 : Tendsto (fun ε : ℝ => ε⁻¹ • Y (p₀ + ε • q)) (𝓝[>] 0) (𝓝 (L q)) := by
      refine ((PiLp.continuous_toLp 2 fun _ : ι => ℝ).tendsto _).comp
        (tendsto_pi_nhds.2 fun j => ?_)
      simpa [h0] using ((((hy j).differentiable (by simp) p₀).hasFDerivAt).hasLineDerivAt
        q).tendsto_slope_zero_right
    have h7 : Tendsto (fun ε => f ε (p₀ + ε • q)) (𝓝[>] 0) (𝓝 (fderiv ℝ B (L q) (U p₀))) := by
      have h8 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (h8.mul (((hm.tendsto p₀).comp h5).mul ((hB.continuous.tendsto _).comp h6))).add
        ((((hB'.comp continuous_fst).clm_apply continuous_snd).tendsto (L q, U p₀)).comp
          (h6.prodMk_nhds ((hU.tendsto p₀).comp h5)))
    refine h7.congr' ?_
    filter_upwards [h5.eventually (prod_mem_nhds univ_mem hK')] with ε hε
    exact (indicator_of_mem hε _).symm
  have h5 (q : ℝ × ℝ) : fderiv ℝ B (L q) (U p₀) = W v₀ p₀ * η (L q) := by
    have h6 := (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt.mul
      (hη.differentiable (by simp) (L q)).hasFDerivAt
    have h7 : EuclideanSpace.proj (𝕜 := ℝ) i₀ (L q) = 0 := by simp [L, i₀, hv₀]
    have h8 : fderiv ℝ B (L q) = _ := h6.fderiv
    simp [h8, h7, U, i₀, mul_comm]
  have h6 : W v₀ p₀ * ∫ q in D, η (L q) = 0 := by
    rw [← integral_const_mul]
    simp only [← h5]
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < c / 2 by positivity)] with ε hε
    exact (h3 hε.1 (by linarith [hε.2])).symm
  have h7 : Continuous fun q => η (L q) := hη.continuous.comp (by fun_prop)
  refine (mul_eq_zero.1 h6).resolve_right (ne_of_gt ?_)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun q => η.nonneg)
    (h7.continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
  refine Measure.measure_pos_of_mem_nhds volume (x := 0) (inter_mem (h7.isOpen_support.mem_nhds ?_)
    (Metric.closedBall_mem_nhds _ (by positivity)))
  have h8 : L 0 = 0 := by
    ext j
    simp [L]
  simp [h8, η.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]

/-- **Localisation.**  A vector field `W` along a surface `y` in the dual of a vector space is
tangent to the surface at a point if the distribution `m - div W` on the surface vanishes. -/
theorem exists_forall_eq_fderiv {y W : V →ₗ[ℝ] ℝ × ℝ → ℝ} {m : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hy : ∀ v, ContDiff ℝ ∞ (y v)) (hW : ∀ v, Continuous (W v)) (hm : Continuous m)
    (hWi : ∀ v, IntegrableOn (W v) (univ ×ˢ Icc (-π) π)) (hmi : IntegrableOn m (univ ×ˢ Icc (-π) π))
    (h : ∀ v r, ∫ p in univ ×ˢ Icc (-π) π, m p * cos (y v p + r) - W v p * sin (y v p + r) = 0)
    (hinj : ∀ p ∈ univ ×ˢ Icc (-π) π, (∀ v, y v p = y v (t₀, 0)) → p = (t₀, 0))
    (hends : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → ∃ z : V → ℝ → ℝ,
      (∀ v, TendstoUniformlyOn (fun t α => y v (t, α)) (z v) l (Icc (-π) π)) ∧
        ∀ α ∈ Icc (-π) π, ∃ v, z v α ≠ y v (t₀, 0))
    (himm : ∀ p : ℝ × ℝ, (∀ v, fderiv ℝ (y v) (t₀, 0) p = 0) → p = 0) :
    ∃ p : ℝ × ℝ, ∀ v, W v (t₀, 0) = fderiv ℝ (y v) (t₀, 0) p := by
  -- the surface moved to the origin
  set x : V →ₗ[ℝ] ℝ × ℝ → ℝ :=
    { toFun v p := y v p - y v (t₀, 0)
      map_add' v w := by
        ext p
        simp only [map_add, Pi.add_apply]
        ring
      map_smul' r v := by
        ext p
        simp [mul_sub] }
  have hxy (v : V) : fderiv ℝ (x v) (t₀, 0) = fderiv ℝ (y v) (t₀, 0) := fderiv_sub_const _
  -- the differentials as a linear map to the dual plane
  set L : V →ₗ[ℝ] Module.Dual ℝ (ℝ × ℝ) :=
    { toFun v := fderiv ℝ (y v) (t₀, 0)
      map_add' v w := by
        rw [map_add, fderiv_add ((hy v).differentiable (by simp) _)
          ((hy w).differentiable (by simp) _)]
        rfl
      map_smul' r v := by
        rw [map_smul, fderiv_const_smul ((hy v).differentiable (by simp) _)]
        rfl }
  have h1 : (LinearMap.proj (t₀, 0)).comp W ∈ LinearMap.range L.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    refine eq_zero_of_fderiv_eq_zero (y := x) isCompact_Icc
      (Icc_mem_nhds (neg_lt_zero.2 pi_pos) pi_pos) (fun v => (hy v).sub contDiff_const) hW hm hWi
      hmi (fun v r => ?_) (fun v => sub_self _) (fun p hp hv => hinj p hp fun v =>
        sub_eq_zero.1 (hv v)) (fun l hl => ?_) (fun p hp => ?_) ?_
    · refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (h v (r - y v (t₀, 0)))
      simp only [x, LinearMap.coe_mk, AddHom.coe_mk, sub_add_eq_add_sub, add_sub_assoc]
    · obtain ⟨z, hz, hz'⟩ := hends l hl
      refine ⟨fun v α => z v α - y v (t₀, 0),
        fun v => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_,
        fun α hα => (hz' α hα).imp fun v hv => sub_ne_zero.2 hv⟩
      simpa [x] using Metric.tendstoUniformlyOn_iff.1 (hz v) ε hε
    · exact himm p fun v => hxy v ▸ hp v
    · rw [hxy]
      exact ContinuousLinearMap.coe_injective hv
  obtain ⟨φ, hφ⟩ := h1
  exact ⟨(Module.evalEquiv ℝ (ℝ × ℝ)).symm φ, fun v => (LinearMap.congr_fun hφ v).symm.trans
    (Module.apply_evalEquiv_symm_apply ℝ (ℝ × ℝ) (L v) φ).symm⟩

end FurtherProofs.MonopoleKnot
