/-
Gauges of connections whose self-dual curvature is bounded in a Lebesgue space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Local.SlowGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.HoleGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.SlowGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.SmallCurvature

/-!
# Gauges and Lebesgue spaces

A connection form with small energy on a ball has a gauge in which the form and its derivatives are
bounded by the energy.  If the self-dual curvature is bounded in `L^(5/2)`, the integral of its
square over a ball of radius `s` is at most a multiple of `s ^ (4 / 5)`.  The same is then true for
the energy of the form, and the form is in `L⁵`.

## Main results

* `FurtherProofs.PropertyP.exists_local_gauge_of_growth`: gauges on balls.
* `FurtherProofs.PropertyP.exists_chart_gauge_of_eLpNorm`: gauges in adapted charts.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- **Local gauges.**  A connection form with small curvature on a ball has a gauge in which the
form and its derivatives are bounded by the curvature.  If the self-dual curvature is bounded, up to
a small multiple of the curvature, by a function with a growth exponent `d > 2 / 3`, the form is in
`L⁵`. -/
theorem exists_local_gauge_of_growth {d : ℝ} (hd : 2 / 3 < d) (hd1 : d < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ R D : ℝ, 0 < R → ∃ K : ℝ, ∀ (A : E₄ → E₄ →L[ℝ] ℍ[ℝ]) (f : E₄ → ℝ),
      ContDiffOn ℝ ∞ A (closedBall 0 R) → (∀ x ∈ closedBall 0 R, ∀ v, (A x v).re = 0) →
      ∫ x in ball 0 R, curvatureSq A x ≤ ε → IntegrableOn f (ball 0 R) →
      (∀ x ∈ ball 0 R, 0 ≤ f x ∧ selfDualSq A x ≤ ε * curvatureSq A x + f x) →
      (∀ x s, 0 < s → ball x s ⊆ ball 0 R → ∫ y in ball x s, f y ≤ D * s ^ d) →
      ∃ u : E₄ → ℍ[ℝ], ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
        ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖Local.components (gaugeForm u A x)‖ ^ 2 +
          gradSq (fun y => Local.components (gaugeForm u A y)) x) ≤
            C * ∫ x in ball 0 R, curvatureSq A x ∧
        ∫⁻ x in ball 0 (R / 4), ‖Local.components (gaugeForm u A x)‖ₑ ^ 5 ≤ ENNReal.ofReal K := by
  have hd0 : 0 < d := by linarith
  obtain ⟨ε₁, C₁, hε₁, hC₁, hgauge⟩ := exists_coulomb_gauge_growth one_pos
  obtain ⟨ε₂, C₂, hε₂, hC₂, hgrow⟩ := exists_growth_rpow hd0 hd1
  refine ⟨min (min ε₁ ε₂) (min (ε₂ / (4 * C₁)) (ε₂ / 2)), C₁, by positivity, hC₁, fun R D hR => ?_⟩
  set ε := min (min ε₁ ε₂) (min (ε₂ / (4 * C₁)) (ε₂ / 2))
  obtain ⟨C₅, hC₅, h5⟩ := exists_lintegral_pow_five_le_of_growth isDiracSymbol_deformationSymbol hd
    hd1.le (r := R / 4) (R := R / 2) (by positivity) (by linarith)
  set Q := C₂ * (4 * (C₁ * ε) / (R / 2) ^ d + |D|) +
    (R ^ 2 + 1) * (C₁ * ε) * (1 + ((R / 2) ^ d)⁻¹) with hQ
  refine ⟨C₅ * Q ^ (5 / 2 : ℝ), fun A f hA hre hE hf hSD hD => ?_⟩
  obtain ⟨u, hu, hu1, hdiv, hbd, -⟩ := hgauge A 0 R hR hA hre
    (hE.trans ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨u, hu, hu1, hbd, ?_⟩
  have ha : ContDiffOn ℝ ∞ (gaugeForm u A) (closedBall 0 R) := contDiffOn_gaugeForm hA hu hu1
  set b : E₄ → FormSpace := fun x => Local.components (gaugeForm u A x)
  have hb : ContDiffOn ℝ ∞ b (closedBall 0 R) := Local.components.contDiff.comp_contDiffOn ha
  have hi : IntegrableOn (fun x => ‖b x‖ ^ 2) (ball 0 R) :=
    ((hb.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hg : IntegrableOn (gradSq b) (ball 0 R) := integrableOn_gradSq hR (hb.of_le (by simp))
  have hg0 (x) : 0 ≤ gradSq b x := gradSq_nonneg b x
  have hε : 0 < ε := by positivity
  have hbε : ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖b x‖ ^ 2 + gradSq b x) ≤ C₁ * ε :=
    hbd.trans (mul_le_mul_of_nonneg_left hE hC₁.le)
  have htot : ∫ x in ball 0 R, (‖b x‖ ^ 2 + gradSq b x) ≤ (R ^ 2 + 1) * (C₁ * ε) :=
    (integral_sq_add_gradSq_le hR hi hg).trans (by gcongr)
  have hRd : 0 < (R / 2) ^ d := by positivity
  have hb2 : ball (0 : E₄) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  -- small balls
  have hsmall (x : E₄) (hx : x ∈ ball 0 (R / 4)) (s : ℝ) (hs : s ∈ Ioc 0 (R / 2)) :
      ∫ y in ball x s, ((s ^ 2)⁻¹ * ‖b y‖ ^ 2 + gradSq b y) ≤
        C₂ * (4 * (C₁ * ε) / (R / 2) ^ d + |D|) * s ^ d := by
    have hsub : ball x (R / 2) ⊆ ball 0 R := ball_subset_ball' (by linarith [mem_ball.1 hx])
    have hc : IntegrableOn (fun y => 2 * curvatureSq A y) (ball 0 R) :=
      (integrableOn_curvatureSq hR hA).const_mul 2
    have hw : IntegrableOn (fun y => 4 * ((R ^ 2)⁻¹ * ‖b y‖ ^ 2 + gradSq b y)) (ball 0 R) :=
      ((hi.const_mul _).add hg).const_mul 4
    have hc0 (y) : 0 ≤ 2 * curvatureSq A y := mul_nonneg zero_le_two (curvatureSq_nonneg A y)
    have hn := hsub.trans ball_subset_closedBall
    refine hgrow (gaugeForm u A) (f ⊓ fun y => 2 * curvatureSq A y) x (R / 2) (4 * (C₁ * ε)) |D|
      (half_pos hR) ⟨ha.mono hn, hi.mono_set hsub, hg.mono_set hsub, fun y hy => hdiv y (hsub hy),
        ?_⟩ ?_ ((hf.mono_set hsub).inf (hc.mono_set hsub))
      (fun y hy => le_inf (hSD y (hsub hy)).1 (hc0 y)) (fun y hy => ?_) ?_ (fun t ht => ?_) s hs
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hbε four_pos.le)
      rw [← integral_const_mul]
      refine (setIntegral_mono (((hi.mono_set hsub).const_mul _).add (hg.mono_set hsub))
        (hw.mono_set hsub) fun y => ?_).trans (setIntegral_mono_set hw (ae_of_all _ fun y => ?_)
          hsub.eventuallyLE)
      · have h1 : ((R / 2) ^ 2)⁻¹ = 4 * (R ^ 2)⁻¹ := by
          field_simp
          norm_num
        have h2 := hg0 y
        change ((R / 2) ^ 2)⁻¹ * ‖b y‖ ^ 2 + gradSq b y ≤ _
        rw [h1]
        linarith
      · have := hg0 y
        positivity
    · have h1 : ε ≤ ε₂ / (4 * C₁) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    · have hA' : ContDiffAt ℝ ∞ A y := hA.contDiffAt (closedBall_mem_nhds_of_mem (hsub hy))
      change selfDualSq (gaugeForm u A) y ≤ ε₂ * curvatureSq (gaugeForm u A) y +
        min (f y) (2 * curvatureSq A y)
      rw [selfDualSq_gaugeForm hu.contDiffAt (hu1 y) hA',
        curvatureSq_gaugeForm hu.contDiffAt (hu1 y) hA', ← min_add_add_left]
      have h1 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
      have h2 := curvatureSq_nonneg A y
      exact le_min ((hSD y (hsub hy)).2.trans (by gcongr))
        ((selfDualSq_le_curvatureSq y).trans (le_add_of_nonneg_left (by positivity)))
    · refine (setIntegral_mono ((hf.mono_set hsub).inf (hc.mono_set hsub)) (hc.mono_set hsub)
        fun y => inf_le_right).trans ((setIntegral_mono_set hc (ae_of_all _ hc0)
          hsub.eventuallyLE).trans ?_)
      have h1 : ε ≤ ε₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [integral_const_mul]
      linarith
    · have hst : ball x t ⊆ ball 0 R := (ball_subset_ball ht.2).trans hsub
      refine (setIntegral_mono ((hf.mono_set hst).inf (hc.mono_set hst)) (hf.mono_set hst)
        fun y => inf_le_left).trans ((hD x t ht.1 hst).trans ?_)
      have := ht.1
      gcongr
      exact le_abs_self D
  have hQ1 : 0 ≤ (R ^ 2 + 1) * (C₁ * ε) := by positivity
  have hQ2 : 0 ≤ C₂ * (4 * (C₁ * ε) / (R / 2) ^ d + |D|) := by positivity
  refine h5 (f := b) (c := 0) (Q := Q) ((hb.mono (hb2.trans ball_subset_closedBall)).of_le
    (by simp)) (by positivity) ((hi.add hg).mono_set hb2) ?_ fun x hx s hs => ?_
  · refine (setIntegral_mono_set (hi.add hg) (ae_of_all _ fun x => add_nonneg (sq_nonneg _) (hg0 x))
      hb2.eventuallyLE).trans (htot.trans ?_)
    have h1 : 0 ≤ (R ^ 2 + 1) * (C₁ * ε) * ((R / 2) ^ d)⁻¹ := by positivity
    linarith
  · have hs0 : 0 < s ^ d := Real.rpow_pos_of_pos hs.1 d
    rcases le_or_gt s (R / 2) with h | h
    · have hsub : ball x s ⊆ ball 0 R := ball_subset_ball' (by linarith [mem_ball.1 hx])
      refine (setIntegral_mono_set ((hi.add hg).mono_set hsub) (ae_of_all _ fun x =>
        add_nonneg (sq_nonneg _) (hg0 x)) inter_subset_right.eventuallyLE).trans
          ((setIntegral_mono ((hi.add hg).mono_set hsub) (((hi.mono_set hsub).const_mul _).add
            (hg.mono_set hsub)) fun y => ?_).trans ((hsmall x hx s ⟨hs.1, h⟩).trans ?_))
      · exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv₀ (pow_pos hs.1 2)).2
          (pow_le_one₀ hs.1.le hs.2.le))) le_rfl
      · gcongr
        exact le_add_of_nonneg_right (by positivity)
    · refine (setIntegral_mono_set (hi.add hg) (ae_of_all _ fun x => add_nonneg (sq_nonneg _)
        (hg0 x)) (inter_subset_left.trans hb2).eventuallyLE).trans (htot.trans ?_)
      have h1 : (R / 2) ^ d ≤ s ^ d := Real.rpow_le_rpow (by positivity) h.le hd0.le
      calc (R ^ 2 + 1) * (C₁ * ε) = (R ^ 2 + 1) * (C₁ * ε) * ((R / 2) ^ d)⁻¹ * (R / 2) ^ d := by
            rw [inv_mul_cancel_right₀ hRd.ne']
        _ ≤ Q * s ^ d := by
            gcongr
            have h2 : 0 ≤ (R ^ 2 + 1) * (C₁ * ε) * ((R / 2) ^ d)⁻¹ := by positivity
            linarith

/-- The integral over a small ball of a function with a bound in `L^(5/4)`. -/
theorem setIntegral_ball_le_of_lintegral_rpow {g : E₄ → ℝ} {x : E₄} {s : ℝ} (hs : 0 < s)
    (hg : AEStronglyMeasurable g (volume.restrict (ball x s))) (hg0 : ∀ y, 0 ≤ g y) {Λ : ℝ≥0}
    (h : ∫⁻ y in ball x s, ENNReal.ofReal (g y) ^ (5 / 4 : ℝ) ≤ Λ) :
    ∫ y in ball x s, g y ≤
      Λ ^ (4 / 5 : ℝ) * volume.real (ball (0 : E₄) 1) ^ (1 / 5 : ℝ) * s ^ (4 / 5 : ℝ) := by
  have hpq : (5 / 4 : ℝ).HolderConjugate 5 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball x s)) hpq
    hg.aemeasurable.ennreal_ofReal (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ, one_div_div] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans ?_)
  have hV : volume (ball x s) = ENNReal.ofReal (s ^ 4 * volume.real (ball (0 : E₄) 1)) := by
    rw [Measure.addHaar_ball _ _ hs.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), ofReal_measureReal measure_ball_lt_top.ne]
  have h2 : (s ^ 4 * volume.real (ball (0 : E₄) 1)) ^ (1 / 5 : ℝ) =
      volume.real (ball (0 : E₄) 1) ^ (1 / 5 : ℝ) * s ^ (4 / 5 : ℝ) := by
    rw [Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_natCast,
      ← Real.rpow_mul hs.le, mul_comm]
    norm_num
  rw [hV, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), h2, mul_assoc,
    ENNReal.ofReal_mul (p := (Λ : ℝ) ^ (4 / 5 : ℝ)) (by positivity), ← NNReal.coe_rpow,
    ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  gcongr

/-- The norm of a self-dual form. -/
theorem norm_selfDualForm_sq {X : Type*} (f : Fin 3 → X → ℍ[ℝ]) (x : X) :
    ‖selfDualForm f x‖ ^ 2 = ∑ i, ‖f i x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp [selfDualForm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- **Gauges in adapted charts.**  A connection with small energy on a ball in an adapted chart has
a gauge in which the form and its derivatives are bounded by the energy.  If the self-dual curvature
is in `L^(5/2)`, the form is in `L⁵`. -/
theorem exists_chart_gauge_of_eLpNorm (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ θ₀ ε₀ C : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 256 ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (p : E₄ → M) (r : M → E₄) (R₀ R : ℝ) (Λ : ℝ≥0), IsFrameChart he p r R₀ θ₀ → 0 < R → R < R₀ →
      ∃ K : ℝ, ∀ A : Fin 4 → M → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) →
        (∀ i x, (A i x).re = 0) → ∀ ε ∈ Icc 0 ε₀,
        ∫⁻ x in p '' ball 0 R, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤
          ENNReal.ofReal ε →
        eLpNorm (selfDualForm (selfDualCurvature he A)) (5 / 2)
          ((frameVolume e).restrict (p '' ball 0 R)) ≤ Λ →
        ∃ u : E₄ → ℍ[ℝ], ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
          ∫ x in ball 0 R, ((R ^ 2)⁻¹ *
            ‖Local.components (gaugeForm u (formPullback he p A) x)‖ ^ 2 +
              gradSq (fun y => Local.components (gaugeForm u (formPullback he p A) y)) x) ≤ C * ε ∧
          ∫⁻ x in ball 0 (R / 4), ‖Local.components (gaugeForm u (formPullback he p A) x)‖ₑ ^ 5 ≤
            ENNReal.ofReal K := by
  obtain ⟨ε₁, C, hε₁, hC, hgauge⟩ := exists_local_gauge_of_growth (d := 4 / 5) (by norm_num)
    (by norm_num)
  refine ⟨min (1 / 256) (√ε₁ / 471), ε₁ / 68, C * 68, lt_min (by norm_num) (by positivity),
    min_le_left _ _, by positivity, by positivity, fun p r R₀ R Λ hp hR hRR => ?_⟩
  have hb : closedBall (0 : E₄) R ⊆ ball 0 R₀ := closedBall_subset_ball hRR
  obtain ⟨K, hK⟩ := hgauge R (2 * ((2 * Λ ^ (5 / 2 : ℝ) : ℝ≥0) ^ (4 / 5 : ℝ) *
    volume.real (ball (0 : E₄) 1) ^ (1 / 5 : ℝ))) hR
  refine ⟨K, fun A hA hre ε hε hE hΛ => ?_⟩
  have hEn := hp.integral_sum_norm_formCurvature_sq_le (min_le_left _ _) measurableSet_ball
    (ball_subset_closedBall.trans hb) hA hε.1 hE
  set S : M → ℝ := fun x => ∑ i, ‖selfDualCurvature he A i x‖ ^ 2
  have hS : Continuous S := continuous_finsetSum _ fun i _ =>
    ((contMDiff_curvature he hA _ _).add (contMDiff_curvature he hA _ _)).continuous.norm.pow 2
  have hSp : ContinuousOn (S ∘ p) (closedBall 0 R) :=
    hS.comp_continuousOn (hp.contMDiffOn.continuousOn.mono hb)
  have hSi : IntegrableOn (S ∘ p) (ball 0 R) :=
    (hSp.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hS0 (x) : 0 ≤ S x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key := hK (formPullback he p A) (fun y => 2 * S (p y))
    ((contDiffOn_formPullback isOpen_ball hp.contMDiffOn hA).mono hb)
    (fun x _ => re_formPullback hre) ?_ (hSi.const_mul 2)
    (fun x hx => ⟨mul_nonneg zero_le_two (hS0 _), ?_⟩) fun x s hs hxs => ?_
  · obtain ⟨u, hu, hu1, hbd, h5⟩ := key
    refine ⟨u, hu, hu1, hbd.trans ?_, h5⟩
    calc _ ≤ C * (68 * ε) := by gcongr; exact hEn
      _ = _ := by ring
  · refine hEn.trans ?_
    have := hε.2
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  · have hxR : x ∈ ball 0 R₀ := hb (ball_subset_closedBall hx)
    refine (hp.sum_norm_formCurvature_sq_le (min_le_left _ _) hxR hA).2.trans ?_
    rw [add_comm]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (curvatureSq_nonneg _ x)) le_rfl
    have h1 : 471 * min (1 / 256) (√ε₁ / 471) ≤ √ε₁ := by
      have := min_le_right (1 / 256) (√ε₁ / 471)
      rw [le_div_iff₀ (by norm_num)] at this
      linarith
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt hε₁.le)
  · have hsR : ball x s ⊆ ball 0 R₀ := (hxs.trans ball_subset_closedBall).trans hb
    rw [integral_const_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (setIntegral_ball_le_of_lintegral_rpow hs
      (hSi.mono_set hxs).aestronglyMeasurable (fun y => hS0 _) ?_) zero_le_two
    refine ((hp.setLIntegral_image_le measurableSet_ball hsR
      (f := fun x => ENNReal.ofReal (S x) ^ (5 / 4 : ℝ)) (by fun_prop)).2).trans ?_
    rw [ENNReal.coe_mul]
    gcongr
    · exact le_rfl
    · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness), one_div,
        ENNReal.rpow_inv_le_iff (by norm_num), ENNReal.toReal_div, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofNat] at hΛ
      rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
      refine (lintegral_mono_set (image_mono hxs)).trans (le_of_eq_of_le ?_ hΛ)
      refine lintegral_congr fun z => ?_
      rw [show S z = _ from (norm_selfDualForm_sq _ z).symm, ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

end FurtherProofs.PropertyP
