/-
Zeros of vector valued solutions of a Cauchy-Riemann inequality are isolated.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Division
import Canon.Lemmas.RiemannSurface.Similarity.Principle

/-!
# Isolated zeros

Let a map `h` of class `C¹` of a disc into a complex Banach space satisfy
`‖∂h/∂x + i ∂h/∂y‖ ≤ C ‖h‖`.  Division by many zeros near the centre makes the map small near the
centre, compared with its values away from it, so zeros that accumulate make the map vanish.

## Main results

* `HolomorphicCurve.norm_le_zeroPolynomial`: the estimate for a map with given zeros.
* `HolomorphicCurve.eventually_eq_zero_of_frequently`: zeros that accumulate.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real NNReal

noncomputable section

namespace HolomorphicCurve

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [NormedSpace ℂ F] in
/-- A bounded Lipschitz map is bounded by a multiple of the polynomial with some of its zeros. -/
theorem exists_norm_le_zeroPolynomial {v : ℂ → F} {L : ℝ≥0} (hL : LipschitzWith L v) {B : ℝ}
    (hB : ∀ z, ‖v z‖ ≤ B) (S : Finset ℂ) (hS : ∀ s ∈ S, v s = 0) :
    ∃ M, ∀ z, ‖v z‖ ≤ M * ‖zeroPolynomial S z‖ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨B, by simpa [zeroPolynomial] using hB⟩
  | insert a S ha ih =>
    obtain ⟨M, hM⟩ := ih fun s hs => hS s (Finset.mem_insert_of_mem hs)
    have hcont : Continuous fun z => ‖zeroPolynomial S z‖ := by
      unfold zeroPolynomial
      fun_prop
    have h0 : 0 < ‖zeroPolynomial S a‖ := norm_pos_iff.2 (zeroPolynomial_ne_zero ha)
    obtain ⟨σ, hσ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self h0)))
    set c := ‖zeroPolynomial S a‖ / 2
    have hc : 0 < c := half_pos h0
    refine ⟨|M| / σ + L / c, fun z => ?_⟩
    rw [zeroPolynomial_insert ha, norm_mul, add_mul]
    by_cases hz : z ∈ ball a σ
    · have h1 : ‖v z‖ ≤ L * ‖z - a‖ := by
        have := hL.norm_sub_le z a
        rwa [hS a (Finset.mem_insert_self a S), sub_zero] at this
      have h2 : L * ‖z - a‖ ≤ L / c * (‖z - a‖ * ‖zeroPolynomial S z‖) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc]
        gcongr
        exact (hball z hz).le
      have h3 : 0 ≤ |M| / σ * (‖z - a‖ * ‖zeroPolynomial S z‖) := by positivity
      linarith
    · have h1 : σ ≤ ‖z - a‖ := not_lt.1 fun h => hz (mem_ball_iff_norm.2 h)
      have h2 : |M| * ‖zeroPolynomial S z‖ ≤ |M| / σ * (‖z - a‖ * ‖zeroPolynomial S z‖) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_assoc, mul_comm _ σ]
        gcongr
      have h3 : 0 ≤ L / c * (‖z - a‖ * ‖zeroPolynomial S z‖) := by positivity
      have h4 := (hM z).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _))
      linarith

/-- **The estimate for a map with given zeros.**  The constant `κ` is the integral of the Cauchy
kernel over a disc that contains the differences of the points of the support. -/
theorem norm_le_zeroPolynomial [CompleteSpace F] {v : ℂ → F} (hv : ContDiff ℝ 1 v) {z₀ : ℂ}
    {r δ C A : ℝ} (hr : 2 * r < δ) (hs : tsupport v ⊆ closedBall z₀ r) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hκ : C * ∫ ζ in ball (0 : ℂ) δ, ‖CauchyTransform.kernel ζ‖ ≤ 1 / 2) (S : Finset ℂ)
    (hS : ∀ s ∈ S, v s = 0)
    (hle : ∀ z, ‖dbar v z‖ ≤ C * ‖v z‖ + A * ‖zeroPolynomial S z‖) (z : ℂ) :
    ‖v z‖ ≤ 2 * (∫ ζ in ball (0 : ℂ) δ, ‖CauchyTransform.kernel ζ‖) * A *
      ‖zeroPolynomial S z‖ := by
  set κ := ∫ ζ in ball (0 : ℂ) δ, ‖CauchyTransform.kernel ζ‖ with hκdef
  have hc : HasCompactSupport v := (isCompact_closedBall z₀ r).of_isClosed_subset
    (isClosed_tsupport v) hs
  obtain ⟨L, hL⟩ := hv.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hv.continuous
  obtain ⟨M, hM⟩ := exists_norm_le_zeroPolynomial hL hB S hS
  set p := zeroPolynomial S
  set m := ⨆ z, ‖v z‖ / ‖p z‖ with hm
  have hbdd : BddAbove (range fun z => ‖v z‖ / ‖p z‖) := by
    refine ⟨|M|, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact div_le_of_le_mul₀ (norm_nonneg _) (abs_nonneg M)
      ((hM z).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)))
  have hm0 : 0 ≤ m := Real.iSup_nonneg fun z => by positivity
  have hκ0 : 0 ≤ κ := integral_nonneg fun _ => norm_nonneg _
  have hkey : ∀ z, ‖v z‖ / ‖p z‖ ≤ κ * (C * m + A) := by
    intro z
    by_cases hz : z ∈ S
    · rw [hS z hz, norm_zero, zero_div]
      positivity
    by_cases hzr : z ∈ closedBall z₀ r
    swap
    · rw [image_eq_zero_of_notMem_tsupport fun h => hzr (hs h), norm_zero, zero_div]
      positivity
    have hp : 0 < ‖p z‖ := norm_pos_iff.2 (zeroPolynomial_ne_zero hz)
    set k : ℂ → ℝ := (ball (0 : ℂ) δ).indicator fun ζ => ‖CauchyTransform.kernel ζ‖ with hk
    have hki : Integrable k := (integrable_indicator_iff measurableSet_ball).2
      ((CauchyTransform.locallyIntegrable_kernel.integrableOn_isCompact
        (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall).norm
    have h1 : ‖∫ ζ, (z - ζ)⁻¹ • (p ζ)⁻¹ • dbar v ζ‖ ≤
        ∫ ζ, 2 * π * (C * m + A) * k (z - ζ) := by
      refine norm_integral_le_of_norm_le ((hki.comp_sub_left z).const_mul _)
        (Eventually.of_forall fun ζ => ?_)
      have hk0 : 0 ≤ k (z - ζ) := indicator_nonneg (fun _ _ => norm_nonneg _) _
      by_cases hζ : ζ ∈ closedBall z₀ r
      swap
      · have h2 : dbar v ζ = 0 := by
          simp [dbar, fderiv_of_notMem_tsupport ℝ fun h => hζ (hs h)]
        rw [h2, smul_zero, smul_zero, norm_zero]
        positivity
      have h2 : z - ζ ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, ← dist_eq_norm]
        have := dist_triangle_right z ζ z₀
        rw [mem_closedBall] at hzr hζ
        linarith
      have h3 : ‖p ζ‖⁻¹ * ‖dbar v ζ‖ ≤ C * m + A := by
        have h4 : C * (‖v ζ‖ / ‖p ζ‖) ≤ C * m :=
          mul_le_mul_of_nonneg_left (le_ciSup hbdd ζ) hC
        have h5 : A * (‖p ζ‖⁻¹ * ‖p ζ‖) ≤ A * 1 :=
          mul_le_mul_of_nonneg_left inv_mul_le_one hA
        calc ‖p ζ‖⁻¹ * ‖dbar v ζ‖ ≤ ‖p ζ‖⁻¹ * (C * ‖v ζ‖ + A * ‖p ζ‖) := by
              gcongr
              exact hle ζ
          _ = C * (‖v ζ‖ / ‖p ζ‖) + A * (‖p ζ‖⁻¹ * ‖p ζ‖) := by ring
          _ ≤ C * m + A := by linarith
      rw [hk, indicator_of_mem h2, CauchyTransform.norm_kernel, norm_smul, norm_smul, norm_inv,
        norm_inv]
      calc ‖z - ζ‖⁻¹ * (‖p ζ‖⁻¹ * ‖dbar v ζ‖) ≤ ‖z - ζ‖⁻¹ * (C * m + A) := by gcongr
        _ = 2 * π * (C * m + A) * ((2 * π)⁻¹ * ‖z - ζ‖⁻¹) := by field_simp
    rw [integral_const_mul, integral_sub_left_eq_self k volume z,
      integral_indicator measurableSet_ball] at h1
    have h2 := congrArg norm (smul_eq_integral_div hv hc S hS hz)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos] at h2
    rw [div_le_iff₀ hp]
    have h3 := mul_le_mul_of_nonneg_left h1 hp.le
    rw [← h2] at h3
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) Real.two_pi_pos
    ring
  have hmκ : m ≤ κ * (C * m + A) := ciSup_le hkey
  have hm2 : m ≤ 2 * κ * A := by nlinarith
  by_cases hz : z ∈ S
  · rw [hS z hz, norm_zero]
    positivity
  · have hp : 0 < ‖p z‖ := norm_pos_iff.2 (zeroPolynomial_ne_zero hz)
    rw [← div_le_iff₀ hp]
    exact (le_ciSup hbdd z).trans hm2

/-- **Zeros that accumulate.**  A map of class `C¹` near a point whose derivative `∂h/∂x + i ∂h/∂y`
is bounded by a multiple of the map vanishes near the point if its zeros accumulate there. -/
theorem eventually_eq_zero_of_frequently [CompleteSpace F] {h : ℂ → F} {z₀ : ℂ} {C : ℝ}
    (hh : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 1 h z) (hle : ∀ᶠ z in 𝓝 z₀, ‖dbar h z‖ ≤ C * ‖h z‖)
    (hz : ∃ᶠ z in 𝓝[≠] z₀, h z = 0) : ∀ᶠ z in 𝓝 z₀, h z = 0 := by
  obtain ⟨δ, hδ, hδC⟩ := CauchyTransform.exists_setIntegral_kernel_lt
    (η := (2 * (|C| + 1))⁻¹) (by positivity)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hh.and hle)
  set r := min (δ / 4) (R / 2) with hr
  have hr0 : 0 < r := by positivity
  have hrδ : 2 * r < δ := by linarith [min_le_left (δ / 4) (R / 2)]
  have hrR : closedBall z₀ r ⊆ ball z₀ R :=
    closedBall_subset_ball (by linarith [min_le_right (δ / 4) (R / 2)])
  set κ := ∫ ζ in ball (0 : ℂ) δ, ‖CauchyTransform.kernel ζ‖
  have hκ : |C| * κ ≤ 1 / 2 := by
    have h1 : |C| * κ ≤ (|C| + 1) * (2 * (|C| + 1))⁻¹ := by
      have : 0 ≤ κ := integral_nonneg fun _ => norm_nonneg _
      gcongr
      linarith
    refine h1.trans (le_of_eq ?_)
    have : |C| + 1 ≠ 0 := by positivity
    field_simp
  let χ : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  set v : ℂ → F := fun z => χ z • h z with hvdef
  have hs : tsupport v ⊆ closedBall z₀ r :=
    (tsupport_smul_subset_left _ _).trans χ.tsupport_eq.subset
  have hv : ContDiff ℝ 1 v := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport v
    · exact χ.contDiffAt.smul (hball z (hrR (hs hz))).1
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz)
  have hc : HasCompactSupport v := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ : ∃ K, ∀ z, ‖dbar v z‖ ≤ K := by
    have h1 := hv.continuous_fderiv one_ne_zero
    obtain ⟨K, hK⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous h1
    refine ⟨K * 1 + K * 1, fun z => ?_⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.le_of_opNorm_le _ (hK z) _).trans_eq (by simp)
    · rw [norm_smul, Complex.norm_I, one_mul]
      exact (ContinuousLinearMap.le_of_opNorm_le _ (hK z) _).trans_eq (by simp)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hinf : (ball z₀ (r / 8) ∩ {z | h z = 0}).Infinite := fun hfin => by
    refine hz ?_
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∉ (ball z₀ (r / 8) ∩ {z | h z = 0}) \ {z₀} :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ (by positivity : 0 < r / 8))] with z h2 h3 h4 h5
    exact h2 ⟨⟨h4, h5⟩, h3⟩
  filter_upwards [ball_mem_nhds z₀ (by positivity : 0 < r / 8)] with z hz8
  have hvz : ∀ z ∈ ball z₀ (r / 2), v z = h z := fun z hz => by
    rw [hvdef]
    simp only
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  have hlim : ∀ N : ℕ, ‖h z‖ ≤ 2 * κ * K * (2 / 3) ^ N := by
    intro N
    obtain ⟨S, hSs, hSN⟩ := hinf.exists_subset_card_eq N
    have h1 := norm_le_zeroPolynomial hv hrδ hs (abs_nonneg C)
      (A := K * ((3 * r / 8) ^ N)⁻¹) (by positivity) hκ S
      (fun s hs => by rw [hvdef]; exact smul_eq_zero_of_right _ (hSs hs).2) (fun ζ => ?_) z
    · rw [hvz z (ball_subset_ball (by linarith) hz8)] at h1
      have h2 : ‖zeroPolynomial S z‖ ≤ (r / 4) ^ N := by
        rw [zeroPolynomial, norm_prod, ← hSN, ← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun s hs => ?_
        have := dist_triangle_right z s z₀
        have h3 := mem_ball.1 (hSs hs).1
        rw [mem_ball] at hz8
        rw [← dist_eq_norm]
        linarith
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
      have h4 : (2 / 3 : ℝ) = (3 * r / 8)⁻¹ * (r / 4) := by field_simp; norm_num
      rw [h4, mul_pow, inv_pow]
      ring
    · by_cases hζ : ζ ∈ ball z₀ (r / 2)
      · have h2 : v =ᶠ[𝓝 ζ] h := by
          filter_upwards [isOpen_ball.mem_nhds hζ] with w hw using hvz w hw
        rw [dbar, h2.fderiv_eq, hvz ζ hζ]
        have h3 := (hball ζ (hrR (ball_subset_closedBall
          (ball_subset_ball (by linarith) hζ)))).2
        have h4 : C * ‖h ζ‖ ≤ |C| * ‖h ζ‖ := by gcongr; exact le_abs_self C
        have h5 : 0 ≤ K * ((3 * r / 8) ^ N)⁻¹ * ‖zeroPolynomial S ζ‖ := by positivity
        rw [dbar] at h3
        linarith
      · have h2 : (3 * r / 8) ^ N ≤ ‖zeroPolynomial S ζ‖ := by
          rw [zeroPolynomial, norm_prod, ← hSN, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun s hs => ?_
          have := dist_triangle ζ s z₀
          have h3 := mem_ball.1 (hSs hs).1
          rw [mem_ball, not_lt] at hζ
          rw [← dist_eq_norm]
          linarith
        have h3 : K ≤ K * ((3 * r / 8) ^ N)⁻¹ * ‖zeroPolynomial S ζ‖ := by
          rw [mul_assoc]
          refine le_mul_of_one_le_right hK0 ?_
          rwa [inv_mul_eq_div, one_le_div (by positivity)]
        have h4 : 0 ≤ |C| * ‖v ζ‖ := by positivity
        linarith [hK ζ]
  have h1 : Tendsto (fun N : ℕ => 2 * κ * K * (2 / 3 : ℝ) ^ N) atTop (𝓝 (2 * κ * K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h1
  exact norm_le_zero_iff.1 (ge_of_tendsto' h1 hlim)

end HolomorphicCurve
