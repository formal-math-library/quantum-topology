/-
The order of the zeros of solutions of a complex linear Cauchy-Riemann equation.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.SimpleZero
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.IsolatedZeros

/-!
# The order of a zero

Let a smooth map `f` of the plane to `ℂ^d` satisfy `∂f/∂x + i ∂f/∂y = Λ f` near a point, for a
smooth field `Λ` of complex matrices.  If it does not vanish near the point, it is a power of the
coordinate centred there times a smooth map that is not zero at the point.

## Main results

* `HolomorphicCurve.exists_eq_smul_of_dbar_eq`: division at a zero.
* `HolomorphicCurve.exists_eq_pow_smul_of_dbar_eq`: the order of a zero.
-/

open Filter FloerAnalysis Metric Set
open scoped ContDiff Topology

noncomputable section

namespace HolomorphicCurve

variable {d : ℕ} {f g : ℂ → Fin d → ℂ} {Λ : Fin d → Fin d → ℂ → ℂ} {z₀ z₁ : ℂ} {U : Set ℂ}

/-- The plane with real coordinates. -/
private def ofPair : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm

private theorem ofPair_apply (x : ℝ × ℝ) : ofPair x = x.1 + x.2 * Complex.I :=
  Complex.equivRealProd_symm_apply x

private theorem dbar_comp_ofPair (hg : ContDiff ℝ ∞ g) (i : Fin d) (x : ℝ × ℝ) :
    Orientation.dbar (fun x => g (ofPair x) i) x = dbar g (ofPair x) i := by
  have h1 := (hasFDerivAt_pi'.1 (hg.differentiable (by simp) (ofPair x)).hasFDerivAt i).comp x
    ofPair.hasFDerivAt
  rw [Orientation.dbar, show fderiv ℝ (fun x => g (ofPair x) i) x = _ from h1.fderiv, dbar]
  simp [ofPair_apply]

/-- The iterated derivatives of a solution vanish at a zero. -/
private theorem iterate_dbar_sum_eq_zero {F : Fin d → ℝ × ℝ → ℂ} {L : Fin d → Fin d → ℝ × ℝ → ℂ}
    {p : ℝ × ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hL : ∀ i j, ContDiff ℝ ∞ (L i j))
    (h0 : ∀ i, F i p = 0)
    (h : ∀ᶠ x in 𝓝 p, ∀ i, Orientation.dbar (F i) x = ∑ j, L i j x * F j x) (k : ℕ)
    (μ : Fin d → ℝ × ℝ → ℂ) (hμ : ∀ i, ContDiff ℝ ∞ (μ i)) :
    Orientation.dbar^[k] (fun x => ∑ j, μ j x * F j x) p = 0 := by
  induction k generalizing μ with
  | zero => simp [h0]
  | succ k ih =>
    rw [Function.iterate_succ_apply, (Orientation.iterate_dbar_congr (g := fun x =>
      ∑ j, (Orientation.dbar (μ j) x + ∑ i, μ i x * L i j x) * F j x) ?_ k).eq_of_nhds]
    · exact ih _ fun j => (Orientation.contDiff_dbar (hμ j)).add
        (ContDiff.sum fun i _ => (hμ i).mul (hL i j))
    · filter_upwards [h] with x hx
      have h1 (j : Fin d) : DifferentiableAt ℝ (fun x => μ j x * F j x) x :=
        ((hμ j).mul (hF j)).differentiable (by simp) x
      have h2 (j : Fin d) := congrFun (Orientation.dbar_mul (hμ j) (hF j)) x
      have h3 : Orientation.dbar (fun x => ∑ j, μ j x * F j x) x =
          ∑ j, Orientation.dbar (fun x => μ j x * F j x) x := by
        simp only [Orientation.dbar]
        rw [fderiv_fun_sum fun j _ => h1 j]
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      rw [h3]
      simp only [h2, hx, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i j => μ i x * (L i j x * F j x))]
      simp only [mul_assoc]

private theorem dbar_smul (hg : DifferentiableAt ℝ g z₁) :
    dbar (fun z => (z - z₀) • g z) z₁ = (z₁ - z₀) • dbar g z₁ := by
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) z₁).sub_const z₀).smul hg.hasFDerivAt
  rw [dbar, show fderiv ℝ (fun z => (z - z₀) • g z) z₁ = _ from h1.fderiv, dbar]
  simp only [id, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_add, one_smul, smul_smul, Complex.I_mul_I]
  module

/-- **Division at a zero.**  The quotient by the coordinate solves the same equation. -/
theorem exists_eq_smul_of_dbar_eq (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : ContDiff ℝ ∞ f)
    (hΛ : ∀ i j, ContDiff ℝ ∞ (Λ i j)) (h0 : f z₀ = 0)
    (h : ∀ z ∈ U, ∀ i, dbar f z i = ∑ j, Λ i j z * f z j) :
    ∃ g : ℂ → Fin d → ℂ, ContDiff ℝ ∞ g ∧ (∀ z, f z = (z - z₀) • g z) ∧
      ∀ z ∈ U, ∀ i, dbar g z i = ∑ j, Λ i j z * g z j := by
  set p : ℝ × ℝ := (z₀.re, z₀.im)
  have hp : ofPair p = z₀ := by simp [ofPair_apply, p]
  have hF (i : Fin d) : ContDiff ℝ ∞ fun x => f (ofPair x) i :=
    (contDiff_pi.1 hf i).comp ofPair.contDiff
  have h1 (i : Fin d) : ∃ G : ℝ × ℝ → ℂ, ContDiff ℝ ∞ G ∧
      ∀ x, f (ofPair x) i = Orientation.planeCoord p x * G x := by
    refine Orientation.exists_eq_planeCoord_mul_of_flat (hF i) fun k => ?_
    have h2 := iterate_dbar_sum_eq_zero (p := p) hF (fun i j => (hΛ i j).comp ofPair.contDiff)
      (fun i => by rw [hp, h0]; rfl) ?_ k (fun j _ => if j = i then 1 else 0)
      fun _ => contDiff_const
    · simpa using h2
    · filter_upwards [ofPair.continuous.continuousAt.eventually_mem
        (hU.mem_nhds (hp.symm ▸ hz₀))] with x hx i
      rw [dbar_comp_ofPair hf, h _ hx]
      rfl
  choose G hG h1 using h1
  have h2 (z : ℂ) : f z = (z - z₀) • fun i => G i (z.re, z.im) := by
    funext i
    have h3 := h1 i (z.re, z.im)
    rw [show ofPair (z.re, z.im) = z by simp [ofPair_apply]] at h3
    rw [h3, Pi.smul_apply, smul_eq_mul]
    congr 1
    apply Complex.ext <;> simp [Orientation.planeCoord, p]
  have h3 : ContDiff ℝ ∞ fun (z : ℂ) i => G i (z.re, z.im) :=
    contDiff_pi.2 fun i => (hG i).comp (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff)
  refine ⟨_, h3, h2, ?_⟩
  set g : ℂ → Fin d → ℂ := fun z i => G i (z.re, z.im)
  have h4 (z : ℂ) (hz : z ∈ U) (hne : z ≠ z₀) (i : Fin d) : dbar g z i = ∑ j, Λ i j z * g z j := by
    have h5 := h z hz i
    rw [funext h2, dbar_smul (h3.differentiable (by simp) z), Pi.smul_apply, smul_eq_mul] at h5
    refine mul_left_cancel₀ (sub_ne_zero.2 hne) (h5.trans ?_)
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  intro z hz i
  by_cases hne : z = z₀
  · subst hne
    have h5 := h3.continuous_fderiv (by simp)
    have h6 : Continuous fun z => dbar g z i := (continuous_apply i).comp
      ((h5.clm_apply continuous_const).add ((h5.clm_apply continuous_const).const_smul Complex.I))
    have h7 : Continuous fun z => ∑ j, Λ i j z * g z j := continuous_finsetSum _ fun j _ =>
      (hΛ i j).continuous.mul ((continuous_apply j).comp h3.continuous)
    refine ((h6.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h7.continuousAt).1
      ?_).eq_of_nhds
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with w hw hw'
      using h4 w hw' hw i
  · exact h4 z hz hne i

/-- A solution that is divisible by all powers of the coordinate vanishes near the point. -/
private theorem eventually_eq_zero_of_forall_pow (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : Continuous f)
    (hΛ : ∀ i j, ContDiff ℝ ∞ (Λ i j)) (h : ∀ n : ℕ, ∃ g : ℂ → Fin d → ℂ, ContDiff ℝ ∞ g ∧
      (∀ z, f z = (z - z₀) ^ n • g z) ∧ ∀ z ∈ U, ∀ i, dbar g z i = ∑ j, Λ i j z * g z j) :
    ∀ᶠ z in 𝓝 z₀, f z = 0 := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    (f := fun z => ∑ i, ∑ j, ‖Λ i j z‖) (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (hΛ i j).continuous.norm).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hf.continuousOn
  have hz₀R := mem_closedBall_self (x := z₀) hR.le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hz₀R)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hz₀R)
  obtain ⟨δ, hδ, hδC⟩ := CauchyTransform.exists_setIntegral_kernel_lt
    (η := (2 * (C + 1))⁻¹) (by positivity)
  set κ := ∫ ζ in ball (0 : ℂ) δ, ‖CauchyTransform.kernel ζ‖
  have hκ0 : 0 ≤ κ := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hκ : C * κ ≤ 1 / 2 := by
    have h1 : C * κ ≤ (C + 1) * (2 * (C + 1))⁻¹ := by
      gcongr
      linarith
    refine h1.trans (le_of_eq ?_)
    have : C + 1 ≠ 0 := by positivity
    field_simp
  set r := min (δ / 4) R
  have hr0 : 0 < r := by positivity
  have hrδ : 2 * r < δ := by linarith [min_le_left (δ / 4) R]
  have hrR : closedBall z₀ r ⊆ closedBall z₀ R := closedBall_subset_closedBall (min_le_right _ _)
  let χ : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  obtain ⟨K, hK⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((χ.contDiff (n := 1)).continuous_fderiv (by simp))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have key (n : ℕ) (z : ℂ) (hz : z ∈ ball z₀ (r / 4)) :
      ‖f z‖ ≤ 2 * κ * (2 * K * M) * (1 / 2) ^ n := by
    obtain ⟨g, hg, hfg, hgU⟩ := h n
    have hs : tsupport (fun z => χ z • g z) ⊆ closedBall z₀ r :=
      (tsupport_smul_subset_left _ _).trans χ.tsupport_eq.subset
    have hv : ContDiff ℝ 1 fun z => χ z • g z := χ.contDiff.smul (hg.of_le (by simp))
    have h1 := norm_le_zeroPolynomial hv hrδ hs hC0
      (A := 2 * K * (M * ((r / 2) ^ n)⁻¹)) (by positivity) hκ ∅ (by simp) (fun ζ => ?_) z
    · rw [mem_ball, dist_eq_norm] at hz
      have h2 : χ z = 1 := χ.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_eq_norm]
        change ‖z - z₀‖ ≤ r / 2
        linarith)
      rw [h2, one_smul, zeroPolynomial, Finset.prod_empty, norm_one, mul_one] at h1
      rw [hfg, norm_smul, norm_pow]
      calc ‖z - z₀‖ ^ n * ‖g z‖ ≤ (r / 4) ^ n * (2 * κ * (2 * K * (M * ((r / 2) ^ n)⁻¹))) := by
            gcongr
        _ = 2 * κ * (2 * K * M) * (1 / 2) ^ n := by
            rw [show r / 4 = r / 2 * (1 / 2) by ring, mul_pow]
            field_simp
    · rw [zeroPolynomial, Finset.prod_empty, norm_one, mul_one]
      by_cases hζ : ζ ∈ closedBall z₀ r
      swap
      · rw [dbar, fderiv_of_notMem_tsupport ℝ fun h => hζ (hs h)]
        simp only [zero_apply, smul_zero, add_zero, norm_zero]
        positivity
      have h2 : ‖fderiv ℝ χ ζ‖ * ‖g ζ‖ ≤ K * (M * ((r / 2) ^ n)⁻¹) := by
        by_cases hζ' : ζ ∈ ball z₀ (r / 2)
        · rw [(χ.eventuallyEq_one_of_mem_ball hζ').fderiv_eq]
          simp only [Pi.one_def, fderiv_fun_const, Pi.zero_apply, norm_zero, zero_mul]
          positivity
        · have h3 := hM ζ (hrR hζ)
          rw [mem_ball, dist_eq_norm, not_lt] at hζ'
          refine mul_le_mul (hK ζ) ?_ (norm_nonneg _) hK0
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
          rw [hfg, norm_smul, norm_pow] at h3
          refine le_trans ?_ h3
          gcongr
      have h3 : HasFDerivAt (fun z => χ z • g z) _ ζ := ((χ.contDiff (n := 1)).differentiable
        one_ne_zero ζ).hasFDerivAt.smul (hg.differentiable (by simp) ζ).hasFDerivAt
      have h4 : ‖dbar g ζ‖ ≤ C * ‖g ζ‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        rw [hgU ζ (hRU (hrR hζ))]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j, ‖Λ i j ζ * g ζ j‖ ≤ ∑ j, ‖Λ i j ζ‖ * ‖g ζ‖ := Finset.sum_le_sum fun j _ => by
              rw [norm_mul]
              gcongr
              exact norm_le_pi_norm _ _
          _ = (∑ j, ‖Λ i j ζ‖) * ‖g ζ‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ C * ‖g ζ‖ := by
              gcongr
              refine le_trans ?_ ((le_abs_self _).trans (hC ζ (hrR hζ)))
              exact Finset.single_le_sum (f := fun i => ∑ j, ‖Λ i j ζ‖)
                (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
      have h5 (w : ℂ) (hw : ‖w‖ = 1) : ‖fderiv ℝ χ ζ w • g ζ‖ ≤ K * (M * ((r / 2) ^ n)⁻¹) := by
        rw [norm_smul]
        refine le_trans ?_ h2
        gcongr
        exact ((fderiv ℝ χ ζ).le_opNorm w).trans_eq (by rw [hw, mul_one])
      have h6 : dbar (fun z => χ z • g z) ζ = χ ζ • dbar g ζ + fderiv ℝ χ ζ 1 • g ζ +
          Complex.I • fderiv ℝ χ ζ Complex.I • g ζ := by
        rw [dbar, h3.fderiv, dbar]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add]
        rw [smul_comm Complex.I (χ ζ)]
        abel
      rw [h6]
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul Complex.I, Complex.norm_I, one_mul, norm_smul (χ ζ)]
      have h7 : ‖χ ζ‖ * ‖dbar g ζ‖ ≤ ‖χ ζ‖ * (C * ‖g ζ‖) := by gcongr
      linarith [h5 1 norm_one, h5 _ Complex.norm_I]
  have h1 : Tendsto (fun n : ℕ => 2 * κ * (2 * K * M) * (1 / 2 : ℝ) ^ n) atTop
      (𝓝 (2 * κ * (2 * K * M) * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h1
  filter_upwards [ball_mem_nhds z₀ (by positivity : 0 < r / 4)] with z hz
    using norm_le_zero_iff.1 (ge_of_tendsto' h1 fun n => key n z hz)

/-- **The order of a zero.**  A solution that does not vanish near a point is a power of the
coordinate times a map without a zero at the point. -/
theorem exists_eq_pow_smul_of_dbar_eq (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : ContDiff ℝ ∞ f)
    (hΛ : ∀ i j, ContDiff ℝ ∞ (Λ i j)) (h : ∀ z ∈ U, ∀ i, dbar f z i = ∑ j, Λ i j z * f z j)
    (hne : ¬∀ᶠ z in 𝓝 z₀, f z = 0) :
    ∃ (n : ℕ) (g : ℂ → Fin d → ℂ), ContDiff ℝ ∞ g ∧ g z₀ ≠ 0 ∧ ∀ z, f z = (z - z₀) ^ n • g z := by
  by_contra! h0
  refine hne (eventually_eq_zero_of_forall_pow hU hz₀ hf.continuous hΛ fun n => ?_)
  induction n with
  | zero => exact ⟨f, hf, fun z => by simp, h⟩
  | succ n ih =>
    obtain ⟨g, hg, hfg, hgU⟩ := ih
    obtain ⟨g', hg', hgg, hgU'⟩ := exists_eq_smul_of_dbar_eq hU hz₀ hg hΛ
      (by_contra fun h1 => (h0 n g hg h1).elim fun z hz => hz (hfg z)) hgU
    exact ⟨g', hg', fun z => by rw [hfg, hgg, smul_smul, pow_succ], hgU'⟩

end HolomorphicCurve
