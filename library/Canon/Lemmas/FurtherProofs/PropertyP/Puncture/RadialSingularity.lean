/-
Anti-self-dual forms in a radial gauge with a weak singularity at the origin.
-/
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.Gauge.RadialGauge.Transport
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.RemovableSingularity

/-!
# Radial forms with a point singularity

In coordinates of a Riemannian four-manifold let a connection form with values in the imaginary
quaternions be anti-self-dual off the origin, and let it agree with a smooth form on the radial
vectors.  If the difference grows less than the inverse of the radius, and the curvature less than
the inverse square, then the form itself is smooth at the origin.

## Main result

* `FurtherProofs.PropertyP.exists_contDiffOn_of_radial`
-/

open Set Metric Filter MeasureTheory
open Gauge.CurvatureEstimates
open scoped ContDiff Quaternion Matrix Topology

noncomputable section

namespace FurtherProofs.PropertyP

open Local

/-- Powers of the radius which are integrable. -/
private theorem integrableOn_norm_rpow {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : Space 4 => ‖y‖ ^ (2 * ε - 4)) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => r ^ (2 * ε - 4))]
  refine (integrableOn_congr_fun (g := fun r : ℝ => r ^ (2 * ε - 1)) (fun r hr => ?_)
    measurableSet_Ioo).2 ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 (by linarith))
  rw [finrank_euclideanSpace_fin]
  show r ^ 3 * r ^ (2 * ε - 4) = _
  rw [← Real.rpow_natCast, ← Real.rpow_add hr.1]
  congr 1
  push_cast
  ring

/-- Homogeneous functions whose derivative grows less than the inverse of the radius. -/
private theorem exists_forall_eq {R ε K : ℝ} (hε : 0 < ε) {w : Space 4 → ℍ[ℝ]}
    (hw : ContDiffOn ℝ ∞ w (ball 0 R \ {0})) (h0 : ∀ y ∈ ball 0 R \ {0}, fderiv ℝ w y y = 0)
    (hK : ∀ y ∈ ball 0 R \ {0}, ‖fderiv ℝ w y‖ ≤ K * ‖y‖ ^ (ε - 1)) :
    ∃ c, ∀ y ∈ ball 0 R \ {0}, w y = c := by
  have ho : IsOpen (ball (0 : Space 4) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hd {y : Space 4} (hy : y ∈ ball (0 : Space 4) R \ {0}) : DifferentiableAt ℝ w y :=
    (hw.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have ht {y : Space 4} (hy : y ∈ ball (0 : Space 4) R \ {0}) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
      t • y ∈ ball (0 : Space 4) R \ {0} := by
    refine ⟨?_, smul_ne_zero ht.1.ne' hy.2⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt (mem_ball_zero_iff.1 hy.1)
  -- the function is constant on the rays
  have h1 {y : Space 4} (hy : y ∈ ball (0 : Space 4) R \ {0}) {t : ℝ} (h : t ∈ Ioc (0 : ℝ) 1) :
      w (t • y) = w y := by
    have h2 (s : ℝ) (hs : s ∈ Icc t 1) : HasDerivAt (fun s : ℝ => w (s • y)) 0 s := by
      have hs0 : 0 < s := h.1.trans_le hs.1
      have h3 := ht hy ⟨hs0, hs.2⟩
      have h4 := h0 _ h3
      rw [map_smul, smul_eq_zero_iff_right hs0.ne'] at h4
      refine ((hd h3).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const y)).congr_deriv ?_
      rw [one_smul, h4]
    have h3 := constant_of_has_deriv_right_zero
      (fun s hs => (h2 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h2 s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 (right_mem_Icc.2 h.2)
    simpa using h3.symm
  refine ho.exists_is_const_of_fderiv_eq_zero (isPreconnected_ball_diff_center (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 R) (fun y hy => (hd hy).differentiableWithinAt) fun y hy => ?_
  -- the derivatives on a ray
  have h2 {t : ℝ} (h : t ∈ Ioc (0 : ℝ) 1) : ‖fderiv ℝ w y‖ ≤ K * ‖y‖ ^ (ε - 1) * t ^ ε := by
    have h3 : fderiv ℝ w y = t • fderiv ℝ w (t • y) := by
      rw [← fderiv_comp_smul]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [ho.mem_nhds hy] with z hz using (h1 hz h).symm
    have h4 : ‖fderiv ℝ w y‖ ≤ t * ‖fderiv ℝ w (t • y)‖ :=
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg h.1.le (ContinuousLinearMap.opNorm_nonneg _)) fun v => by
        rw [h3, smul_apply, norm_smul, Real.norm_of_nonneg h.1.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) h.1.le
    have ht0 := h.1.ne'
    refine h4.trans ((mul_le_mul_of_nonneg_left (hK _ (ht hy h)) h.1.le).trans_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg h.1.le, Real.mul_rpow h.1.le (norm_nonneg y),
      Real.rpow_sub_one ht0]
    field_simp
  have h3 : Tendsto (fun t : ℝ => K * ‖y‖ ^ (ε - 1) * t ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have h4 := (Real.continuousAt_rpow_const 0 ε (.inr hε.le)).tendsto.const_mul
      (K * ‖y‖ ^ (ε - 1))
    rw [Real.zero_rpow hε.ne', mul_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.1 (ge_of_tendsto h3 (by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t h using h2 h))

/-- **Point singularities.**  A form which agrees with a smooth one on the radial vectors, and which
has a weak singularity at the origin, is smooth.  The metric in the coordinates is `Cᵀ * C`, and `Φ`
is the curvature in an orthonormal frame. -/
theorem exists_contDiffOn_of_radial {R : ℝ} (hR : 0 < R) {C : Space 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hC : ∀ i j, ContDiffOn ℝ ∞ (fun y => C y i j) (ball 0 R))
    (hdet : ∀ y ∈ ball 0 R, (C y).det ≠ 0) {A A₀ : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]}
    (hA : ContDiffOn ℝ ∞ A (ball 0 R \ {0})) (hre : ∀ y v, (A y v).re = 0)
    (hA₀ : ContDiffOn ℝ ∞ A₀ (ball 0 R)) (hre₀ : ∀ y v, (A₀ y v).re = 0)
    (hrad : ∀ y ∈ ball 0 R \ {0}, A y y = A₀ y y) {Φ : Space 4 → Fin 4 → Fin 4 → ℍ[ℝ]}
    (hΦ : ∀ y ∈ ball 0 R \ {0}, dualForm (Φ y) = -Φ y ∧ ∀ i j,
      formCurvature A y (basisVec i) (basisVec j) = rotated (C y)ᵀ (Φ y) i j)
    {ε K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hAK : ∀ y ∈ ball 0 R \ {0}, ‖A y - A₀ y‖ ≤ K * ‖y‖ ^ (ε - 1))
    (hΦK : ∀ y ∈ ball 0 R \ {0}, ∀ i j, ‖Φ y i j‖ ≤ K * ‖y‖ ^ (ε - 2)) :
    ∃ δ > 0, δ < R ∧ ∃ A' : Space 4 → Space 4 →L[ℝ] ℍ[ℝ], ContDiffOn ℝ ∞ A' (ball 0 δ) ∧
      EqOn A A' (ball 0 δ \ {0}) := by
  have hR2 : R / 2 < R := half_lt_self hR
  have hsub : ball (0 : Space 4) (R / 2) ⊆ ball 0 R := ball_subset_ball hR2.le
  have hsub' : ball (0 : Space 4) (R / 2) \ {0} ⊆ ball 0 R \ {0} := sdiff_subset_sdiff_left hsub
  have ho (r : ℝ) : IsOpen (ball (0 : Space 4) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  -- the energy is finite
  have hint : IntegrableOn (curvatureSq A) (ball 0 (R / 2) \ {0}) := by
    have h1 (i j : Fin 4) : ∃ B, ∀ y ∈ closedBall (0 : Space 4) (R / 2), ‖C y i j‖ ≤ B :=
      (isCompact_closedBall _ _).exists_bound_of_continuousOn
        ((hC i j).continuousOn.mono (closedBall_subset_ball hR2))
    choose B hB using h1
    have h2 (i j : Fin 4) : 0 ≤ B i j :=
      (norm_nonneg _).trans (hB i j 0 (mem_closedBall_self (by positivity)))
    refine (((integrableOn_norm_rpow hε (half_pos hR)).mono_set sdiff_subset).const_mul
      (∑ i, ∑ j, (∑ k, ∑ l, B k i * B l j * K) ^ 2)).mono' (ContinuousOn.aestronglyMeasurable
        (fun y hy => (continuousAt_curvatureSq (hA.contDiffAt ((ho R).mem_nhds
          (hsub' hy)))).continuousWithinAt) (ho _).measurableSet) ?_
    filter_upwards [ae_restrict_mem (ho _).measurableSet] with y hy
    rw [Real.norm_of_nonneg (curvatureSq_nonneg _ y), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : ‖y‖ ^ (2 * ε - 4) = (‖y‖ ^ (ε - 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
      congr 1
      push_cast
      ring
    rw [h3, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (congrArg norm ((hΦ y (hsub' hy)).2 i j)).trans_le ?_
    simp only [rotated, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l _ => ?_
    rw [norm_smul, norm_mul, mul_assoc (B k i * B l j)]
    have h4 := hB k i y (ball_subset_closedBall hy.1)
    have h5 := hB l j y (ball_subset_closedBall hy.1)
    exact mul_le_mul (mul_le_mul h4 h5 (norm_nonneg _) (h2 k i)) (hΦK y (hsub' hy) k l)
      (norm_nonneg _) (mul_nonneg (h2 k i) (h2 l j))
  obtain ⟨δ, hδ, hδR, u, A', hu, hu1, hA', hre', huA⟩ := exists_gaugeForm_eqOn (half_pos hR)
    (fun i j => (hC i j).mono hsub) (fun y hy => hdet y (hsub hy)) (hA.mono hsub') hre
    (fun y hy => hΦ y (hsub' hy)) hint
  -- radial gauges for the two smooth forms
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  have hgauge {r : ℝ} {B : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]} (hB : ContDiffOn ℝ ∞ B (ball 0 r))
      (hreB : ∀ y v, (B y v).re = 0) : ∃ v : Space 4 → ℍ[ℝ], ContDiffOn ℝ ∞ v (ball 0 r) ∧
        (∀ y ∈ ball 0 r, ‖v y‖ = 1) ∧ ContDiffOn ℝ ∞ (gaugeForm v B) (ball 0 r) ∧
          ∀ y ∈ ball 0 r, gaugeForm v B y y = 0 := by
    obtain ⟨v, hv, hvu, hvr⟩ := Gauge.RadialGauge.exists_unitary_radial hB fun y _ z =>
      Quaternion.star_eq_neg.2 (hreB y z)
    have hv1 (y : Space 4) (hy : y ∈ ball 0 r) : ‖v y‖ = 1 :=
      CStarRing.norm_of_mem_unitary (hvu y hy)
    refine ⟨v, hv, hv1, fun y hy => (contDiffAt_gaugeForm (hv.contDiffAt (isOpen_ball.mem_nhds hy))
      (norm_ne_zero_iff.1 (by simp [hv1 y hy])) (hB.contDiffAt
        (isOpen_ball.mem_nhds hy))).contDiffWithinAt, fun y hy => ?_⟩
    have h1 : (v y)⁻¹ = star (v y) :=
      (eq_inv_of_mul_eq_one_left (Unitary.mem_iff.1 (hvu y hy)).1).symm
    rw [gaugeForm_apply, h1]
    exact (hvr y hy).2
  obtain ⟨v, hv, hv1, hB, hBr⟩ := hgauge hA' hre'
  obtain ⟨w, hw, hw1, hG, hGr⟩ := hgauge hA₀ hre₀
  have hδ2 : ball (0 : Space 4) (δ / 2) \ {0} ⊆ ball 0 δ \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball (half_lt_self hδ).le)
  have hδs : ball (0 : Space 4) δ \ {0} ⊆ ball 0 R \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball (hδR.trans hR2).le)
  have hne {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : x ≠ 0 := norm_ne_zero_iff.1 (by simp [hx])
  have hd {r : ℝ} {f : Space 4 → ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f (ball 0 r)) {y : Space 4}
      (hy : y ∈ ball 0 r) : HasFDerivAt f (fderiv ℝ f y) y :=
    ((hf.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hw' {y : Space 4} (hy : y ∈ ball 0 δ \ {0}) (z : Space 4) :
      fderiv ℝ (fun y => u y * v y) y z = u y * v y * gaugeForm v A' y z - A y z * (u y * v y) := by
    have h1 : HasFDerivAt (fun y => u y * v y) _ y := ((hu.contDiffAt ((ho _).mem_nhds
      hy)).differentiableAt (by simp)).hasFDerivAt.mul' (hd hv hy.1)
    have h2 := DFunLike.congr_fun (huA hy) z
    have h3 : fderiv ℝ u y z = u y * A' y z - A y z * u y := by
      rw [← h2, gaugeForm_apply, mul_add, mul_assoc, mul_inv_cancel_left₀ (hne (hu1 y hy)),
        mul_inv_cancel_left₀ (hne (hu1 y hy)), add_sub_cancel_left]
    rw [h1.fderiv, gaugeForm_apply]
    simp [mul_add, mul_assoc, hne (hv1 y hy.1), h3, sub_mul]
    abel
  -- the quotient of the gauges is constant
  have hfd {y : Space 4} (hy : y ∈ ball 0 δ \ {0}) (z : Space 4) :
      fderiv ℝ (fun y => (w y)⁻¹ * (u y * v y)) y z =
        (w y)⁻¹ * (u y * v y) * gaugeForm v A' y z -
          gaugeForm w A₀ y z * ((w y)⁻¹ * (u y * v y)) -
            (w y)⁻¹ * ((A y - A₀ y) z * (u y * v y)) := by
    have hyR := (hδs hy).1
    have h0 := hne (hw1 y hyR)
    have h1 : DifferentiableAt ℝ (fun y => u y * v y) y := ((hu.contDiffAt ((ho _).mem_nhds
      hy)).differentiableAt (by simp)).mul (hd hv hy.1).differentiableAt
    have h2 : HasFDerivAt (fun y => (w y)⁻¹ * (u y * v y)) _ y :=
      ((hasFDerivAt_inv' (𝕜 := ℝ) h0).comp y (hd hw hyR)).mul' h1.hasFDerivAt
    have h3 : fderiv ℝ w y z = w y * gaugeForm w A₀ y z - A₀ y z * w y := by
      rw [gaugeForm_apply, mul_add, mul_assoc, mul_inv_cancel_left₀ h0, mul_inv_cancel_left₀ h0,
        add_sub_cancel_left]
    rw [h2.fderiv]
    simp [hw' hy, h3, mul_sub, sub_mul, mul_assoc, h0]
    abel
  have hclosed : closedBall (0 : Space 4) (δ / 2) ⊆ ball 0 δ :=
    closedBall_subset_ball (half_lt_self hδ)
  obtain ⟨B, hB1⟩ := (isCompact_closedBall (0 : Space 4) (δ / 2)).exists_bound_of_continuousOn
    (hB.continuousOn.mono hclosed)
  obtain ⟨G, hG1⟩ := (isCompact_closedBall (0 : Space 4) (δ / 2)).exists_bound_of_continuousOn
    (hG.continuousOn.mono (hclosed.trans (ball_subset_ball (hδR.trans hR2).le)))
  have hfK (y : Space 4) (hy : y ∈ ball 0 (δ / 2) \ {0}) :
      ‖fderiv ℝ (fun y => (w y)⁻¹ * (u y * v y)) y‖ ≤
        ((B + G) * (δ / 2) ^ (1 - ε) + K) * ‖y‖ ^ (ε - 1) := by
    have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy.2
    have h1 : ‖y‖ ≤ δ / 2 := (mem_ball_zero_iff.1 hy.1).le
    have h2 : 1 ≤ (δ / 2) ^ (1 - ε) * ‖y‖ ^ (ε - 1) := by
      rw [← neg_sub 1 ε, Real.rpow_neg h0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow h0.le h1 (by linarith)
    have h3 := hAK y (hδs (hδ2 hy))
    have h4 := hB1 y (ball_subset_closedBall hy.1)
    have h5 := hG1 y (ball_subset_closedBall hy.1)
    have hB0 : 0 ≤ B := (ContinuousLinearMap.opNorm_nonneg _).trans h4
    have hG0 : 0 ≤ G := (ContinuousLinearMap.opNorm_nonneg _).trans h5
    have h6 : ‖u y * v y‖ = 1 := by rw [norm_mul, hu1 y (hδ2 hy), hv1 y (hδ2 hy).1, one_mul]
    have h7 : ‖(w y)⁻¹‖ = 1 := by rw [norm_inv, hw1 y (hδs (hδ2 hy)).1, inv_one]
    refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun z => ?_
    · have := (ContinuousLinearMap.opNorm_nonneg _).trans h3
      rw [add_mul]
      positivity
    · rw [hfd (hδ2 hy)]
      refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
      simp only [norm_mul _ (u y * v y), norm_mul _ (gaugeForm v A' y z), norm_mul (w y)⁻¹,
        norm_mul (gaugeForm w A₀ y z), h6, h7, one_mul, mul_one]
      rw [add_mul, add_mul]
      refine add_le_add ?_ ((A y - A₀ y).le_of_opNorm_le h3 z)
      refine (add_le_add ((gaugeForm v A' y).le_of_opNorm_le h4 z)
        ((gaugeForm w A₀ y).le_of_opNorm_le h5 z)).trans ?_
      rw [← add_mul, mul_assoc (B + G)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h2) (norm_nonneg z)
  have hinv {f : Space 4 → ℍ[ℝ]} {y : Space 4} (hf : ContDiffAt ℝ ∞ f y) (h0 : f y ≠ 0) :
      ContDiffAt ℝ ∞ (fun y => (f y)⁻¹) y := by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => z⁻¹) (f y) := by
      simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (f y) h0)
    exact h1.comp y hf
  have hws {y : Space 4} (hy : y ∈ ball 0 δ) : ContDiffAt ℝ ∞ w y ∧ w y ≠ 0 := by
    have h1 := ball_subset_ball (hδR.trans hR2).le hy
    exact ⟨hw.contDiffAt (isOpen_ball.mem_nhds h1), hne (hw1 y h1)⟩
  obtain ⟨c, hc⟩ := exists_forall_eq hε (fun y hy => ((hinv (hws (hδ2 hy).1).1
    (hws (hδ2 hy).1).2).mul ((hu.contDiffAt ((ho _).mem_nhds (hδ2 hy))).mul (hv.contDiffAt
      (isOpen_ball.mem_nhds (hδ2 hy).1)))).contDiffWithinAt) (fun y hy => by
    have h1 := hrad y (hδs (hδ2 hy))
    rw [hfd (hδ2 hy), hBr y (hδ2 hy).1, hGr y (hδs (hδ2 hy)).1, _root_.sub_apply, h1]
    simp) hfK
  -- the form in the inverse gauge
  have hc0 {y : Space 4} (hy : y ∈ ball 0 (δ / 2) \ {0}) : c ≠ 0 := by
    rw [← hc y hy]
    exact mul_ne_zero (inv_ne_zero (hws (hδ2 hy).1).2)
      (mul_ne_zero (hne (hu1 y (hδ2 hy))) (hne (hv1 y (hδ2 hy).1)))
  have : (𝓝[≠] (0 : Space 4)).NeBot := Module.punctured_nhds_neBot ℝ _ 0
  obtain ⟨y₀, hy₀⟩ := Filter.nonempty_of_mem
    (sdiff_mem_nhdsWithin_compl (ball_mem_nhds (0 : Space 4) (half_pos hδ)) {0})
  have hc0 := hc0 hy₀
  refine ⟨δ / 2, half_pos hδ, by linarith, gaugeForm (fun y => (w y * c)⁻¹) (gaugeForm v A'),
    fun y hy => ?_, fun y hy => ContinuousLinearMap.ext fun z => ?_⟩
  · have hy' := ball_subset_ball (half_lt_self hδ).le hy
    have h1 := mul_ne_zero (hws hy').2 hc0
    have h2 : ContDiffAt ℝ ∞ (fun y => (w y * c)⁻¹) y :=
      hinv ((hws hy').1.mul contDiffAt_const) h1
    exact (contDiffAt_gaugeForm (n := ∞) h2 (inv_ne_zero h1)
      (hB.contDiffAt (isOpen_ball.mem_nhds hy'))).contDiffWithinAt
  have h1 : (fun y => u y * v y) =ᶠ[𝓝 y] fun y => w y * c := by
    filter_upwards [(ho _).mem_nhds hy] with z hz
    rw [← hc z hz, mul_inv_cancel_left₀ (hws (hδ2 hz).1).2]
  have h2 := hw' (hδ2 hy) z
  have h0 : w y * c ≠ 0 := mul_ne_zero (hws (hδ2 hy).1).2 hc0
  have h3 : HasFDerivAt (fun y => (w y * c)⁻¹) _ y := (hasFDerivAt_inv' (𝕜 := ℝ) h0).comp y
    (((hws (hδ2 hy).1).1.mul contDiffAt_const).differentiableAt (by simp)).hasFDerivAt
  rw [h1.fderiv_eq, show u y * v y = w y * c from h1.self_of_nhds] at h2
  rw [gaugeForm_apply, h3.fderiv, inv_inv]
  show _ = _ + w y * c * -((w y * c)⁻¹ * fderiv ℝ (fun y => w y * c) y z * (w y * c)⁻¹)
  rw [h2, mul_neg, ← mul_assoc, mul_inv_cancel_left₀ h0, sub_mul, mul_assoc (A y z),
    mul_inv_cancel₀ h0, mul_one]
  abel

end FurtherProofs.PropertyP

end
