/-
Small curvature of connection forms on balls and its fourth power.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.EnergyGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.FifthPower
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.FourthPower

/-!
# Small curvature in `L⁴`

The curvature of a connection form which is small in `L²` on a ball is bounded in `L⁴` on a smaller
ball, if its self-dual part is bounded up to a small multiple of the curvature.

## Main results

* `FurtherProofs.PropertyP.exists_eLpNorm_curvature_four_le`: the bound on one ball.
* `FurtherProofs.PropertyP.exists_forall_eLpNorm_curvature_four_le`: one bound for all balls of a
  radius.
-/

open MeasureTheory Metric Set
open scoped ContDiff Quaternion ENNReal NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {A : E₄ → E₄ →L[ℝ] ℍ[ℝ]} {c : E₄} {R : ℝ}

/-- The square of the self-dual part of the curvature does not depend on the gauge. -/
theorem selfDualSq_gaugeForm {u : E₄ → ℍ[ℝ]} {x : E₄} (hu : ContDiffAt ℝ ∞ u x) (hu1 : ‖u x‖ = 1)
    (hA : ContDiffAt ℝ ∞ A x) : selfDualSq (gaugeForm u A) x = selfDualSq A x := by
  have hu0 : u x ≠ 0 := norm_pos_iff.1 (hu1.symm ▸ one_pos)
  simp only [selfDualSq, selfDual, formCurvature_gaugeForm
    (hu.of_le (WithTop.coe_le_coe.2 le_top)) hu0 (hA.of_le (by simp)), ← mul_add, ← add_mul,
    norm_mul, norm_inv, hu1, inv_one, one_mul, mul_one]

/-- The bound for the fourth power of the curvature on the unit ball. -/
theorem exists_eLpNorm_curvature_four_unitBall_le : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (A : E₄ → E₄ →L[ℝ] ℍ[ℝ]) (Λ E : ℝ), ContDiffOn ℝ ∞ A (closedBall 0 1) →
      (∀ x ∈ closedBall 0 1, ∀ v, (A x v).re = 0) → ∫ x in ball 0 1, curvatureSq A x ≤ E →
      E + Λ ^ 2 ≤ ε → (∀ x ∈ ball 0 1, selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x) →
      eLpNorm (fun x => √(curvatureSq A x)) 4 (volume.restrict (ball 0 (1 / 2))) ≤
        ENNReal.ofReal (C * √(E + Λ ^ 2)) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, hgauge⟩ := exists_coulomb_gauge_growth (θ := 1 / 8) (by norm_num)
  obtain ⟨C₅, hC₅, h5⟩ := exists_lintegral_pow_five_le isDiracSymbol_deformationSymbol
    (r := 3 / 4) (R := 7 / 8) (by norm_num) (by norm_num)
  obtain ⟨δ, K, hδ, hK⟩ := isDiracSymbol_deformationSymbol.exists_eLpNorm_sqrt_gradSq_le
  set P : ℝ := C₅ ^ (1 / 5 : ℝ) * √(64 * C₁) with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨min (min ε₁ 1) (min ((δ / 4) ^ 2) ((δ / (P + 1)) ^ 2)), 3 * K * (2 + P) + 1,
    by positivity, by positivity, fun A Λ E hA hre hE hN hSD => ?_⟩
  set ε := min (min ε₁ 1) (min ((δ / 4) ^ 2) ((δ / (P + 1)) ^ 2)) with hε
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ (δ / 4 : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ (δ / (P + 1) : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hE0 : 0 ≤ E := (integral_nonneg (curvatureSq_nonneg A)).trans hE
  set N := E + Λ ^ 2 with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hEN : E ≤ N := le_add_of_nonneg_right (sq_nonneg Λ)
  obtain ⟨u, hu, hu1, hdiv, hbd, hgrow⟩ := hgauge A 0 1 one_pos hA hre
    ((hE.trans hEN).trans (hN.trans hε1))
  set b := gaugeForm u A with hb
  set a : E₄ → FormSpace := fun x => components (b x) with ha
  have hbs : ContDiffOn ℝ ∞ b (closedBall 0 1) := contDiffOn_gaugeForm hA hu hu1
  have has : ContDiffOn ℝ ∞ a (closedBall 0 1) := components.contDiff.comp_contDiffOn hbs
  have hi : IntegrableOn (fun x => ‖a x‖ ^ 2) (ball 0 1) :=
    ((has.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hg : IntegrableOn (gradSq a) (ball 0 1) := integrableOn_gradSq one_pos (has.of_le (by simp))
  have hig (x : E₄) : 0 ≤ ‖a x‖ ^ 2 + gradSq a x := add_nonneg (sq_nonneg _) (gradSq_nonneg a x)
  have htot : ∫ x in ball 0 1, (‖a x‖ ^ 2 + gradSq a x) ≤ C₁ * N := by
    simp only [one_pow, inv_one, one_mul] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (hE.trans hEN) hC₁.le)
  have hsub : ball (0 : E₄) (7 / 8) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hL5 : ∫⁻ x in ball 0 (3 / 4), ‖a x‖ₑ ^ 5 ≤
      ENNReal.ofReal (C₅ * (64 * C₁ * N) ^ (5 / 2 : ℝ)) := by
    refine h5 (f := a) (c := 0) ((has.mono (hsub.trans ball_subset_closedBall)).of_le (by simp))
      (by positivity) ((hi.add hg).mono_set hsub) ?_ fun x hx s hs => ?_
    · refine (setIntegral_mono_set (hi.add hg) (ae_of_all _ hig) hsub.eventuallyLE).trans
        (htot.trans ?_)
      have : 0 ≤ C₁ * N := by positivity
      linarith
    · rcases le_or_gt s (1 / 8 * 1 / 8) with h | h
      · have hx1 : ball x (1 / 8 * 1) ⊆ ball 0 1 :=
          ball_subset_ball' (by linarith [mem_ball.1 hx])
        obtain ⟨h1, h2⟩ := hgrow x Λ s hx1 (fun y hy => (hSD y (hx1 hy)).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hε1 (curvatureSq_nonneg A y)))) hs.1 h
        have hxs : ball x s ⊆ ball 0 1 := (ball_subset_ball (by linarith)).trans hx1
        have h3 := integral_add (hi.mono_set hxs) (hg.mono_set hxs)
        refine (setIntegral_mono_set ((hi.add hg).mono_set hxs) (ae_of_all _ hig)
          inter_subset_right.eventuallyLE).trans (h3.trans_le ((add_le_add h1 h2).trans ?_))
        have h4 : (∫ x in ball 0 1, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ^ 2) + Λ ^ 2 * 1 ^ 4 ≤ N := by
          rw [one_pow, mul_one]
          exact add_le_add_left hE _
        have h5 : s ^ 3 ≤ s := pow_le_of_le_one hs.1.le hs.2.le (by norm_num)
        have hs0 := hs.1.le
        calc _ ≤ C₁ * s / 1 * N + C₁ * s / 1 * N := by gcongr
          _ ≤ _ := by
            have : 0 ≤ C₁ * N * s := by positivity
            linarith
      · refine (setIntegral_mono_set (hi.add hg) (ae_of_all _ hig)
          (inter_subset_left.trans hsub).eventuallyLE).trans (htot.trans ?_)
        have := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ C₁ * N)
        linarith
  set η : ℝ≥0 := ⟨P * √N, by positivity⟩
  have hη : (η : ℝ) = P * √N := rfl
  have hη5 : eLpNorm a 5 (volume.restrict (ball 0 (3 / 4))) ≤ η := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have h1 : (5 : ℝ≥0∞).toReal = (5 : ℕ) := by simp
    simp only [h1, ENNReal.rpow_natCast]
    refine (ENNReal.rpow_le_rpow hL5 (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
      hη, hP, Real.mul_rpow hC₅ (by positivity), ← Real.rpow_mul (by positivity),
      mul_assoc (C₅ ^ _), ← Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow]
    norm_num
  have hηδ : η ≤ δ := by
    rw [← NNReal.coe_le_coe, hη]
    have h1 : √N ≤ δ / (P + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hN.trans hε4⟩
    rw [le_div_iff₀ (by positivity)] at h1
    have := Real.sqrt_nonneg N
    linarith
  have hAx (x) (hx : x ∈ ball (0 : E₄) 1) : ContDiffAt ℝ ∞ A x :=
    hA.contDiffAt (closedBall_mem_nhds_of_mem hx)
  have hbx (x) (hx : x ∈ ball (0 : E₄) 1) : DifferentiableAt ℝ b x :=
    (hbs.contDiffAt (closedBall_mem_nhds_of_mem hx)).differentiableAt (by simp)
  have hcurv (x) (hx : x ∈ ball (0 : E₄) 1) :
      curvatureSq A x ≤ 8 * gradSq a x + 8 * ‖a x‖ ^ 4 := by
    rw [← curvatureSq_gaugeForm hu.contDiffAt (hu1 x) (hAx x hx)]
    exact sum_norm_sq_formCurvature_le (hbx x hx)
  have hΛ : |Λ| ≤ √N := Real.abs_le_sqrt (le_add_of_nonneg_left hE0)
  have hfin := hK a (2 * ‖Λ‖₊) η (has.mono ball_subset_closedBall) hηδ hη5 fun x hx => ?_
  · calc eLpNorm (fun x => √(curvatureSq A x)) 4 (volume.restrict (ball 0 (1 / 2)))
        ≤ eLpNorm (fun x => (3 : ℝ) * (√(gradSq a x) + ‖a x‖ ^ 2)) 4
            (volume.restrict (ball 0 (1 / 2))) := eLpNorm_mono_ae_real
          (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            refine Real.sqrt_le_iff.2 ⟨by positivity,
              (hcurv x (ball_subset_ball (by norm_num) hx)).trans ?_⟩
            have h1 := Real.sq_sqrt (gradSq_nonneg a x)
            have h2 : 0 ≤ √(gradSq a x) * ‖a x‖ ^ 2 := by positivity
            have h3 : 0 ≤ ‖a x‖ ^ 4 := by positivity
            have h4 := gradSq_nonneg a x
            linarith)
      _ ≤ 3 * (K * ((2 * ‖Λ‖₊ : ℝ≥0) + η)) := by
          refine (eLpNorm_const_smul (3 : ℝ) _ 4 _).trans_le (mul_le_mul' ?_ hfin)
          rw [Real.enorm_of_nonneg (by norm_num), ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (3 * (K * (2 * |Λ| + P * √N))) := by
          rw [← Real.norm_eq_abs, ← coe_nnnorm, ← hη]
          norm_cast
          rw [ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (K : ℝ) * |Λ| ≤ K * √N := by gcongr
          have h2 := Real.sqrt_nonneg N
          linarith
  · have hx1 : x ∈ ball (0 : E₄) 1 := ball_subset_ball (by norm_num) hx
    have h1 : ‖∑ k, deformationSymbol k (pd k a x)‖ ^ 2 ≤
      2 * selfDualSq b x + 96 * ‖a x‖ ^ 4 :=
        norm_sq_deformation_components_le (hbx x hx1) (hdiv x hx1)
    rw [selfDualSq_gaugeForm hu.contDiffAt (hu1 x) (hAx x hx1)] at h1
    refine abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity) |>.2
    have h2 := hSD x hx1
    have h3 := Real.sq_sqrt (gradSq_nonneg a x)
    have h4 : ε * curvatureSq A x ≤ δ ^ 2 / 2 * gradSq a x + 8 * ‖a x‖ ^ 4 := by
      have h4 := mul_le_mul_of_nonneg_left (hcurv x hx1) (by positivity : 0 ≤ ε)
      have h5 := mul_le_mul_of_nonneg_right hε3 (gradSq_nonneg a x)
      have h6 := mul_le_mul_of_nonneg_right hε2 (by positivity : 0 ≤ ‖a x‖ ^ 4)
      linarith
    have h5 : 0 ≤ |Λ| * (δ * √(gradSq a x)) := by positivity
    have h6 : 0 ≤ |Λ| * ‖a x‖ ^ 2 := by positivity
    have h7 : 0 ≤ δ * √(gradSq a x) * ‖a x‖ ^ 2 := by positivity
    have h8 := sq_abs Λ
    have h9 : (δ : ℝ) ^ 2 * √(gradSq a x) ^ 2 = δ ^ 2 * gradSq a x := by rw [h3]
    have h10 : 0 ≤ ‖a x‖ ^ 4 := by positivity
    have h11 := sq_nonneg Λ
    simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_ofNat]
    linarith

/-- Balls in rescaled coordinates. -/
theorem map_add_smul_restrict (c : E₄) (hR : 0 < R) (ρ : ℝ) :
    (volume.restrict (ball 0 ρ)).map (fun y : E₄ => c + R • y) =
      ENNReal.ofReal (R ^ 4)⁻¹ • volume.restrict (ball c (R * ρ)) := by
  have hm : Measurable fun y : E₄ => c + R • y := by fun_prop
  have h1 : (fun y : E₄ => c + R • y) ⁻¹' ball c (R * ρ) = ball 0 ρ := by
    ext y
    rw [mem_preimage, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
      mul_lt_mul_iff_right₀ hR, mem_ball_zero_iff]
  have h2 : (volume : Measure E₄).map (fun y => c + R • y) = ENNReal.ofReal (R ^ 4)⁻¹ • volume := by
    rw [← Function.comp_def (fun y => c + y) fun y => R • y,
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hR.ne',
      Measure.map_smul, map_add_left_eq_self, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity)]
  rw [← h1, ← Measure.restrict_map hm measurableSet_ball, h2, Measure.restrict_smul]

/-- **Small curvature is bounded in `L⁴`.**  On a ball let the curvature of a connection form be
small in `L²`, and let its self-dual part be bounded, up to a small multiple of the curvature.  Then
the curvature is bounded in `L⁴` on the ball with half the radius. -/
theorem exists_eLpNorm_curvature_four_le : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
      (c : EuclideanSpace ℝ (Fin 4)) (R Λ E : ℝ), 0 < R → ContDiffOn ℝ ∞ A (closedBall c R) →
      (∀ x ∈ closedBall c R, ∀ v, (A x v).re = 0) → ∫ x in ball c R, curvatureSq A x ≤ E →
      E + Λ ^ 2 * R ^ 4 ≤ ε →
      (∀ x ∈ ball c R, selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x) →
      eLpNorm (fun x => √(curvatureSq A x)) 4 (volume.restrict (ball c (R / 2))) ≤
        ENNReal.ofReal (C * √(E + Λ ^ 2 * R ^ 4) / R) := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_eLpNorm_curvature_four_unitBall_le
  refine ⟨ε, C, hε, hC, fun A c R Λ E hR hA hre hE hN hSD => ?_⟩
  have hφ : MeasurableEmbedding fun y : E₄ => c + R • y :=
    ((Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft c)).measurableEmbedding
  have hcl (y : E₄) (hy : y ∈ closedBall 0 1) : c + R • y ∈ closedBall c R := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.1 hy)
  have hop (y : E₄) (hy : y ∈ ball 0 1) : c + R • y ∈ ball c R := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hy)
  have hd (y : E₄) (hy : y ∈ ball 0 1) : DifferentiableAt ℝ A (c + R • y) :=
    (hA.contDiffAt (closedBall_mem_nhds_of_mem (hop y hy))).differentiableAt (by simp)
  have hmap := map_add_smul_restrict c hR
  have key := h (rescale c R A) (Λ * R ^ 2) E (hA.comp (by fun_prop) hcl |>.const_smul R)
    (fun y hy v => ?_) ?_ (by convert hN using 2; ring) fun y hy => ?_
  · have h1 : eLpNorm (fun y => √(curvatureSq (rescale c R A) y)) 4
        (volume.restrict (ball 0 (1 / 2))) =
          ENNReal.ofReal R * eLpNorm (fun x => √(curvatureSq A x)) 4
            (volume.restrict (ball c (R / 2))) :=
      calc _ = eLpNorm (fun y => R ^ 2 * √(curvatureSq A (c + R • y))) 4
              (volume.restrict (ball 0 (1 / 2))) := eLpNorm_congr_ae
            (ae_restrict_of_forall_mem measurableSet_ball fun y hy => by
              rw [curvatureSq_rescale (hd y (ball_subset_ball (by norm_num) hy)),
                Real.sqrt_mul (by positivity), show R ^ 4 = (R ^ 2) ^ 2 by ring,
                Real.sqrt_sq (by positivity)])
        _ = ‖R ^ 2‖ₑ * eLpNorm ((fun x => √(curvatureSq A x)) ∘ fun y => c + R • y) 4
              (volume.restrict (ball 0 (1 / 2))) := eLpNorm_const_smul (R ^ 2) _ 4 _
        _ = _ := by
          rw [← hφ.eLpNorm_map_measure, hmap, eLpNorm_smul_measure_of_ne_top (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), smul_eq_mul, ← mul_assoc,
            Real.enorm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
            mul_one_div]
          congr 2
          have h1 : (1 / 4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ)⁻¹ := by simp
          rw [h1, Real.inv_rpow (by positivity), Real.pow_rpow_inv_natCast hR.le (by norm_num),
            pow_two, mul_inv_cancel_right₀ hR.ne']
    rw [h1] at key
    rw [ENNReal.ofReal_div_of_pos hR, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hR).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    convert key using 4
    ring
  · rw [rescale, smul_apply, Quaternion.re_smul, hre _ (hcl y hy), smul_zero]
  · refine le_trans (le_of_eq ?_) hE
    have h1 : ∫ y in ball 0 1, curvatureSq (rescale c R A) y =
        ∫ y in ball 0 1, R ^ 4 * curvatureSq A (c + R • y) :=
      setIntegral_congr_fun measurableSet_ball fun y hy => curvatureSq_rescale (hd y hy)
    rw [h1, integral_const_mul, ← hφ.integral_map (fun x => curvatureSq A x), hmap, mul_one,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      mul_inv_cancel_left₀ (by positivity)]
  · rw [selfDualSq_rescale (hd y hy), curvatureSq_rescale (hd y hy)]
    have h1 := mul_le_mul_of_nonneg_left (hSD _ (hop y hy)) (by positivity : 0 ≤ R ^ 4)
    linarith

/-- **Small curvature is bounded in `L⁴`**, uniformly for all balls of one radius. -/
theorem exists_forall_eLpNorm_curvature_four_le : ∃ ε : ℝ, 0 < ε ∧ ∀ R Λ : ℝ, 0 < R → ∃ C : ℝ≥0,
    ∀ (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
      (c : EuclideanSpace ℝ (Fin 4)), ContDiffOn ℝ ∞ A (closedBall c R) →
      (∀ x ∈ closedBall c R, ∀ v, (A x v).re = 0) → ∫ x in ball c R, curvatureSq A x ≤ ε →
      (∀ x ∈ ball c R, selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x) →
      eLpNorm (fun x => √(curvatureSq A x)) 4 (volume.restrict (ball c (R / 2))) ≤ C := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_eLpNorm_curvature_four_le
  refine ⟨ε / 2, half_pos hε, fun R Λ hR => ?_⟩
  obtain ⟨r, hr, hrR, hrΛ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ R / 2 ∧ Λ ^ 2 * r ^ 4 ≤ ε / 2 := by
    refine ⟨min (R / 2) (min 1 (ε / 2 / (Λ ^ 2 + 1))), by positivity, min_le_left _ _, ?_⟩
    set r := min (R / 2) (min 1 (ε / 2 / (Λ ^ 2 + 1)))
    have h1 : r ≤ ε / 2 / (Λ ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : r ^ 4 ≤ r :=
      pow_le_of_le_one (by positivity) ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    calc Λ ^ 2 * r ^ 4 ≤ (Λ ^ 2 + 1) * (ε / 2 / (Λ ^ 2 + 1)) := by
          gcongr
          exacts [by linarith, h2.trans h1]
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨t, ht, htf, htc⟩ := (isCompact_closedBall (0 : E₄) (R / 2)).finite_cover_balls
    (half_pos hr)
  have := htf.to_subtype
  have := Fintype.ofFinite t
  set M : ℝ≥0∞ := ENNReal.ofReal (C * √ε / r)
  have hM : (Fintype.card t * M ^ 4) ^ (4 : ℝ)⁻¹ ≠ ⊤ := by finiteness
  refine ⟨((Fintype.card t * M ^ 4) ^ (4 : ℝ)⁻¹).toNNReal, fun A c hA hre hE hSD => ?_⟩
  have h4 (D : Set E₄) : eLpNorm (fun x => √(curvatureSq A x)) 4 (volume.restrict D) =
      (∫⁻ x in D, ‖√(curvatureSq A x)‖ₑ ^ 4) ^ (4 : ℝ)⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
      one_div]
    norm_cast
  have h1 (x : t) : ∫⁻ y in ball (c + x) (r / 2), ‖√(curvatureSq A y)‖ₑ ^ 4 ≤ M ^ 4 := by
    have hx : dist (c + x) c ≤ R / 2 := by simpa [dist_eq_norm] using ht x.2
    have hcl : closedBall (c + (x : E₄)) r ⊆ closedBall c R :=
      closedBall_subset_closedBall' (by linarith)
    have hop : ball (c + (x : E₄)) r ⊆ ball c R := ball_subset_ball' (by linarith)
    have h2 := h A (c + x) r Λ (ε / 2) hr (hA.mono hcl) (fun y hy => hre y (hcl hy))
      ((setIntegral_mono_set (integrableOn_curvatureSq hR hA) (ae_of_all _ (curvatureSq_nonneg A))
        hop.eventuallyLE).trans hE) (by linarith) fun y hy => (hSD y (hop hy)).trans (by
          have := mul_nonneg hε.le (curvatureSq_nonneg A y)
          linarith)
    have h3 : ENNReal.ofReal (C * √(ε / 2 + Λ ^ 2 * r ^ 4) / r) ≤ M := by
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
      linarith
    rw [h4, ENNReal.rpow_inv_le_iff (by norm_num)] at h2
    refine h2.trans ?_
    norm_cast
    exact pow_le_pow_left₀ zero_le h3 4
  rw [ENNReal.coe_toNNReal hM, h4]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hsub : ball c (R / 2) ⊆ ⋃ x : t, ball (c + x) (r / 2) := fun y hy => by
    have hy' : y - c ∈ closedBall 0 (R / 2) :=
      mem_closedBall_zero_iff.2 (mem_ball_iff_norm.1 hy).le
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (htc hy')
    refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    rwa [mem_ball_iff_norm, ← sub_sub, ← mem_ball_iff_norm]
  calc _ ≤ ∑' x : t, ∫⁻ y in ball (c + x) (r / 2), ‖√(curvatureSq A y)‖ₑ ^ 4 :=
        (lintegral_mono_set hsub).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' _x : t, M ^ 4 := ENNReal.tsum_le_tsum h1
    _ = _ := by simp

end FurtherProofs.PropertyP
