/-
Typical points of an invariant quadratic differential in the half-plane.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.MeanValue
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Typical points of an invariant quadratic differential

For a group acting by isometries with a fundamental domain `D`, the integral over `D` of the
averages of an invariant function over balls of radius `R` is the area of a ball times the integral
of the function over `D`.  By Markov's inequality an invariant function `f` of integral at most one
therefore controls, outside a set of small mass for `f`, the averages of any other invariant
density by a multiple of its own value.  For the density `y² ‖ψ‖` of a holomorphic quadratic
differential the mean value property turns the average into a supremum.

## Main results

* `Kleinian.Gluing.setLIntegral_lintegral_ball`: averages over balls, unfolded.
* `Kleinian.Gluing.exists_invariant_exceptional`: Markov's inequality for them.
* `Kleinian.Gluing.exists_typical`: the typical points of a quadratic differential.
-/

open Metric Set MeasureTheory Function Pointwise
open scoped ENNReal NNReal Real UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

section Unfolding

variable {G X : Type*} [Group G] [Countable G] [PseudoMetricSpace X] [MulAction G X]
  [IsIsometricSMul G X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure G X μ] {D : Set X} {R : ℝ}

omit [Group G] [Countable G] [MulAction G X] [IsIsometricSMul G X] [SMulInvariantMeasure G X μ] in
/-- The average over balls of a measurable function is measurable. -/
theorem measurable_lintegral_ball {F : X → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x => ∫⁻ y in ball x R, F y ∂μ := by
  have h : Measurable fun p : X × X => {q : X × X | dist q.2 q.1 < R}.indicator (F ∘ Prod.snd) p :=
    (hF.comp measurable_snd).indicator
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  convert h.lintegral_prod_right' (ν := μ) using 1
  funext x
  rw [← lintegral_indicator measurableSet_ball]
  exact lintegral_congr fun y => by by_cases hy : dist y x < R <;> simp [indicator, hy]

omit [Countable G] [SecondCountableTopology X] [SFinite μ] in
/-- The average over balls of an invariant function is invariant. -/
theorem lintegral_ball_smul {F : X → ℝ≥0∞} (hFG : ∀ (g : G) x, F (g • x) = F x) (g : G) (x : X) :
    ∫⁻ y in ball (g • x) R, F y ∂μ = ∫⁻ y in ball x R, F y ∂μ := by
  rw [← (measurePreserving_smul g μ).setLIntegral_comp_preimage_emb
    (measurableEmbedding_const_smul g) F (ball (g • x) R), preimage_smul, Metric.smul_ball,
    inv_smul_smul]
  exact lintegral_congr fun y => hFG g y

/-- **Averages over balls, unfolded.** -/
theorem setLIntegral_lintegral_ball (hD : IsFundamentalDomain G D μ) {F : X → ℝ≥0∞}
    (hF : Measurable F) (hFG : ∀ (g : G) x, F (g • x) = F x) :
    ∫⁻ x in D, ∫⁻ y in ball x R, F y ∂μ ∂μ = ∫⁻ y in D, μ (ball y R) * F y ∂μ := by
  classical
  have hk : ∀ g : G, Measurable fun p : X × X =>
      {q : X × X | dist (g • q.2) q.1 < R}.indicator (fun q => F q.2) p := fun g =>
    (hF.comp measurable_snd).indicator
      (measurableSet_lt (((measurable_const_smul g).comp measurable_snd).dist measurable_fst)
        measurable_const)
  have hball : ∀ (g : G) x y, {q : X × X | dist (g • q.2) q.1 < R}.indicator (fun q => F q.2) (x, y)
      = F y * (ball x R).indicator 1 (g • y) := fun g x y => by
    by_cases h : dist (g • y) x < R <;> simp [indicator, h]
  calc ∫⁻ x in D, ∫⁻ y in ball x R, F y ∂μ ∂μ
      = ∫⁻ x in D, ∑' g : G, ∫⁻ y in D, F y * (ball x R).indicator 1 (g • y) ∂μ ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_indicator measurableSet_ball, hD.lintegral_eq_tsum'']
        refine tsum_congr fun g => lintegral_congr fun y => ?_
        by_cases h : g • y ∈ ball x R <;> simp [indicator, h, hFG]
    _ = ∑' g : G, ∫⁻ x in D, ∫⁻ y in D, F y * (ball x R).indicator 1 (g • y) ∂μ ∂μ :=
        lintegral_tsum fun g => by
          simpa only [← hball g] using
            ((hk g).lintegral_prod_right' (ν := μ.restrict D)).aemeasurable
    _ = ∑' g : G, ∫⁻ y in D, ∫⁻ x in D, F y * (ball x R).indicator 1 (g • y) ∂μ ∂μ :=
        tsum_congr fun g => lintegral_lintegral_swap (by
          simpa only [uncurry_def, ← hball g] using (hk g).aemeasurable)
    _ = ∫⁻ y in D, ∑' g : G, ∫⁻ x in D, F y * (ball x R).indicator 1 (g • y) ∂μ ∂μ :=
        (lintegral_tsum fun g => by
          simpa only [← hball g] using
            ((hk g).lintegral_prod_left' (μ := μ.restrict D)).aemeasurable).symm
    _ = ∫⁻ y in D, μ (ball y R) * F y ∂μ := by
        refine lintegral_congr fun y => ?_
        rw [← setLIntegral_one, ← lintegral_indicator measurableSet_ball, hD.lintegral_eq_tsum',
          ← ENNReal.tsum_mul_right]
        refine tsum_congr fun g => ?_
        have hm : Measurable fun x : X => (ball y R).indicator (fun _ => (1 : ℝ≥0∞)) (g⁻¹ • x) :=
          (measurable_const.indicator measurableSet_ball).comp (measurable_const_smul g⁻¹)
        rw [← lintegral_mul_const _ hm]
        refine lintegral_congr fun x => ?_
        have hd : dist (g⁻¹ • x) y = dist (g • y) x := by
          rw [← dist_smul g, smul_inv_smul, dist_comm]
        by_cases h : dist (g • y) x < R <;> simp [indicator, mul_comm, hd, h]

/-- **Markov's inequality for the averages.**  Outside an invariant set of small mass for `f`, the
averages of `F` are controlled by its total mass times `f`. -/
theorem exists_invariant_exceptional (hD : IsFundamentalDomain G D μ) {f F : X → ℝ≥0∞}
    (hf : Measurable f) (hF : Measurable F) (hfG : ∀ (g : G) x, f (g • x) = f x)
    (hFG : ∀ (g : G) x, F (g • x) = F x) {v κ M : ℝ≥0} (hv : ∀ y, μ (ball y R) ≤ v) (hκ : κ ≠ 0)
    (hM : ∫⁻ x in D, F x ∂μ ≤ M) :
    ∃ B : Set X, MeasurableSet B ∧ (∀ (g : G) x, g • x ∈ B ↔ x ∈ B) ∧
      ∫⁻ x in D ∩ B, f x ∂μ ≤ κ ∧
      ∀ x ∉ B, ∫⁻ y in ball x R, F y ∂μ ≤ (v * M / κ : ℝ≥0) * f x := by
  set S : X → ℝ≥0∞ := fun x => ∫⁻ y in ball x R, F y ∂μ
  have hS : Measurable S := measurable_lintegral_ball hF
  set B : Set X := {x | ((v * M / κ : ℝ≥0) : ℝ≥0∞) * f x < S x}
  have hB : MeasurableSet B := measurableSet_lt (hf.const_mul _) hS
  refine ⟨B, hB, fun g x => ?_, ?_, fun x hx => not_lt.1 hx⟩
  · simp only [B, S, mem_ofPred_eq, hfG, lintegral_ball_smul hFG]
  have hle : ∫⁻ x in D, S x ∂μ ≤ ((v * M : ℝ≥0) : ℝ≥0∞) := by
    rw [setLIntegral_lintegral_ball hD hF hFG, ENNReal.coe_mul]
    calc ∫⁻ y in D, μ (ball y R) * F y ∂μ ≤ ∫⁻ y in D, v * F y ∂μ :=
          lintegral_mono fun y => by gcongr; exact hv y
      _ ≤ v * M := by rw [lintegral_const_mul _ hF]; gcongr
  by_cases hvM : v * M = 0
  · -- the averages vanish almost everywhere on `D`
    rw [hvM, ENNReal.coe_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff hS] at hle
    have hnull : μ (D ∩ B) = 0 := by
      rw [inter_comm, ← Measure.restrict_apply hB]
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hle)
      exact (lt_of_le_of_lt bot_le hx).ne'
    rw [setLIntegral_measure_zero _ _ hnull]
    exact bot_le
  · have hstep : ((v * M / κ : ℝ≥0) : ℝ≥0∞) * ∫⁻ x in D ∩ B, f x ∂μ ≤
        ((v * M / κ : ℝ≥0) : ℝ≥0∞) * κ := by
      rw [← lintegral_const_mul _ hf, ← ENNReal.coe_mul, div_mul_cancel₀ _ hκ]
      refine le_trans ?_ hle
      rw [inter_comm, ← Measure.restrict_restrict hB]
      exact (setLIntegral_mono hS fun x hx => le_of_lt hx).trans (setLIntegral_le_lintegral _ _)
    refine (ENNReal.mul_le_mul_iff_right ?_ ENNReal.coe_ne_top).1 hstep
    simpa [hκ] using hvM

end Unfolding

section HalfPlane

open UpperHalfPlane

/-- Balls of one radius have one area. -/
theorem volume_ball_eq (z : ℍ) (R : ℝ) : volume (ball z R) = volume (ball I R) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) I z
  rw [← Metric.smul_ball g I R]
  exact measure_smul volume (g : GL (Fin 2) ℝ) (ball I R)

/-- The hyperbolic integral of `y² g` is the Euclidean integral of `g`. -/
theorem setLIntegral_sq_mul {s : Set ℍ} (hs : MeasurableSet s) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z in s, ENNReal.ofReal (z.im ^ 2) * g z = ∫⁻ z in (↑) '' s, g z := by
  have hw : Measurable fun z : ℍ =>
      ((((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0)) : ℝ≥0∞) := by
    refine measurable_coe_nnreal_ennreal.comp ?_
    have hc : Continuous fun z : ℍ => NNReal.mk z.im z.im_pos.le :=
      UpperHalfPlane.continuous_im.subtype_mk _
    exact ((continuous_const.div₀ hc fun z : ℍ => NNReal.ne_iff.mp z.im_ne_zero).pow 2).measurable
  have hf : Measurable fun z : ℍ => ENNReal.ofReal (z.im ^ 2) * g z :=
    ((UpperHalfPlane.continuous_im.pow 2).measurable.ennreal_ofReal).mul
      (hg.comp measurable_coe)
  have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  rw [volume_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hw hf hs,
    ← inter_eq_self_of_subset_left (image_subset_range UpperHalfPlane.coe s),
    ← Measure.restrict_restrict' measurableEmbedding_coe.measurableSet_range,
    ← hmp.setLIntegral_comp_emb measurableEmbedding_coe]
  refine lintegral_congr fun z => ?_
  have h : ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) * (z.im ^ 2).toNNReal = 1 := by
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg z.im)]
    field_simp [z.im_ne_zero]
  simp only [Pi.mul_apply, ENNReal.ofReal, ← mul_assoc, ← ENNReal.coe_mul, h, ENNReal.coe_one,
    one_mul]

/-- The density of a quadratic differential at a point is at most a multiple of its mass on a
hyperbolic ball about it. -/
theorem sq_mul_enorm_le_setLIntegral_ball {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ {z | 0 < z.im}) (hψm : Measurable ψ) {r : ℝ} (hr : 0 < r) (z : ℍ) :
    ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ ≤ ENNReal.ofReal (π * (1 - Real.exp (-r)) ^ 2)⁻¹ *
      ∫⁻ w in ball z r, ENNReal.ofReal (w.im ^ 2) * ‖ψ w‖ₑ := by
  set s : ℝ := 1 - Real.exp (-r)
  have hs : 0 < s := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hs1 : s < 1 := sub_lt_self _ (Real.exp_pos _)
  set ρ : ℝ := z.im * s
  have hρ : 0 < ρ := mul_pos z.im_pos hs
  have hρy : ρ < z.im := mul_lt_of_lt_one_right z.im_pos hs1
  have hsub : closedBall (z : ℂ) ρ ⊆ {w | 0 < w.im} := fun w hw => by
    have := (Complex.abs_im_le_norm (w - z)).trans (mem_closedBall_iff_norm.1 hw)
    rw [Complex.sub_im, coe_im, abs_le] at this
    show 0 < w.im
    linarith
  have hball : ball (z : ℂ) ρ ⊆ (↑) '' ball z r := by
    rw [image_coe_ball]
    refine ball_subset_ball' (le_of_eq ?_)
    have hd : dist (z : ℂ) (z.center r) = z.im * (Real.cosh r - 1) := by
      have hre : (z : ℂ).re = (z.center r : ℂ).re := by simp
      rw [Complex.dist_of_re_eq hre, coe_im, coe_im, center_im, dist_comm, Real.dist_eq,
        abs_of_nonneg (by nlinarith [z.im_pos, Real.one_le_cosh r])]
      ring
    rw [hd, show Real.sinh r = Real.cosh r - Real.exp (-r) by
      linarith [Real.cosh_sub_sinh r]]
    ring
  have hi : IntegrableOn ψ (ball (z : ℂ) ρ) :=
    ((hψ.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hmv := ENNReal.ofReal_le_ofReal
    (Kleinian.PoincareSeries.mul_norm_le_setIntegral_norm (hψ.mono hsub) hρ)
  rw [ofReal_integral_norm_eq_lintegral_enorm hi] at hmv
  rw [setLIntegral_sq_mul measurableSet_ball hψm.enorm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (hmv.trans (lintegral_mono_set hball)) _)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [ρ]
  field_simp

/-- **Typical points.**  An invariant differential of mass at most one has, outside a set of small
mass, a density that controls it on a ball of given radius, and with it the mass there of an
invariant density of small integral. -/
theorem exists_typical (R : ℝ) {κ : ℝ≥0} (hκ : κ ≠ 0) :
    ∃ C : ℝ≥0, ∀ (G : Type*) [Group G] [Countable G] [MulAction G ℍ] [IsIsometricSMul G ℍ]
      [SMulInvariantMeasure G ℍ volume] (D : Set ℍ) (ψ : ℂ → ℂ) (g : ℍ → ℝ≥0∞) (η : ℝ≥0),
      IsFundamentalDomain G D → DifferentiableOn ℂ ψ {z | 0 < z.im} → Measurable ψ →
      (∀ (a : G) (z : ℍ), ENNReal.ofReal ((a • z).im ^ 2) * ‖ψ (a • z : ℍ)‖ₑ =
        ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ) →
      ∫⁻ z in D, ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ ≤ 1 →
      Measurable g → (∀ (a : G) z, g (a • z) = g z) → ∫⁻ z in D, g z ≤ η →
      ∃ B : Set ℍ, MeasurableSet B ∧ (∀ (a : G) z, a • z ∈ B ↔ z ∈ B) ∧
        ∫⁻ z in D ∩ B, ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ ≤ κ ∧
        ∀ z ∉ B, ψ z ≠ 0 ∧
          (∀ w ∈ ball z R, ENNReal.ofReal (w.im ^ 2) * ‖ψ w‖ₑ ≤
            C * (ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ)) ∧
          ∫⁻ w in ball z R, g w ≤ (C * η : ℝ≥0) * (ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ) := by
  set v : ℝ≥0 := (volume (ball I (|R| + 1))).toNNReal
  have hv : ∀ z : ℍ, volume (ball z (|R| + 1)) ≤ v := fun z => by
    rw [volume_ball_eq, ENNReal.coe_toNNReal (isBounded_ball.measure_lt_top).ne]
  set c : ℝ≥0 := ((π * (1 - Real.exp (-1 : ℝ)) ^ 2)⁻¹).toNNReal
  refine ⟨max (c * (v * 1 / (κ / 2))) (v / (κ / 2)), ?_⟩
  intro G _ _ _ _ _ D ψ g η hD hψ hψm hψG hψ1 hg hgG hgη
  set f : ℍ → ℝ≥0∞ := fun z => ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ with hf
  have hfm : Measurable f :=
    ((UpperHalfPlane.continuous_im.pow 2).measurable.ennreal_ofReal).mul
      (hψm.comp measurable_coe).enorm
  have hκ2 : κ / 2 ≠ 0 := div_ne_zero hκ two_ne_zero
  obtain ⟨B₁, hB₁, hB₁G, hB₁κ, hB₁f⟩ := exists_invariant_exceptional (R := |R| + 1) hD hfm hfm hψG
    hψG hv hκ2 (M := 1) (by simpa using hψ1)
  obtain ⟨B₂, hB₂, hB₂G, hB₂κ, hB₂g⟩ := exists_invariant_exceptional (R := |R| + 1) hD hfm hg hψG
    hgG hv hκ2 hgη
  refine ⟨(B₁ ∪ B₂) ∪ {z | f z = 0}, (hB₁.union hB₂).union (hfm (measurableSet_singleton 0)),
    fun a z => ?_, ?_, fun z hz => ?_⟩
  · simp only [mem_union, hB₁G, hB₂G, mem_ofPred_eq, hf, hψG]
  · have hzero : ∫⁻ z in D ∩ {z | f z = 0}, f z = 0 := by
      have hm : MeasurableSet {z | f z = 0} := hfm (measurableSet_singleton 0)
      rw [inter_comm, ← Measure.restrict_restrict hm]
      exact setLIntegral_eq_zero hm fun z hz => hz
    calc ∫⁻ z in D ∩ ((B₁ ∪ B₂) ∪ {z | f z = 0}), f z
        ≤ (∫⁻ z in D ∩ B₁, f z) + (∫⁻ z in D ∩ B₂, f z) + ∫⁻ z in D ∩ {z | f z = 0}, f z := by
          rw [inter_union_distrib_left, inter_union_distrib_left]
          exact (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
      _ ≤ κ := by
          rw [hzero, add_zero]
          refine (add_le_add hB₁κ hB₂κ).trans_eq ?_
          rw [← ENNReal.coe_add, add_halves]
  simp only [mem_union, not_or, mem_ofPred_eq] at hz
  refine ⟨fun h => hz.2 (by simp [hf, h]), fun w hw => ?_, ?_⟩
  · have hsub : ball w 1 ⊆ ball z (|R| + 1) :=
      ball_subset_ball' (by have := mem_ball.1 hw; linarith [le_abs_self R])
    refine (sq_mul_enorm_le_setLIntegral_ball hψ hψm one_pos w).trans ?_
    refine (mul_le_mul_right ((lintegral_mono_set hsub).trans (hB₁f z hz.1.1)) _).trans ?_
    rw [← mul_assoc, show ENNReal.ofReal _ = (c : ℝ≥0∞) from rfl, ← ENNReal.coe_mul]
    gcongr
    exact_mod_cast le_max_left _ _
  · refine (lintegral_mono_set (ball_subset_ball (by linarith [le_abs_self R]))).trans
      ((hB₂g z hz.1.2).trans ?_)
    gcongr
    refine le_trans (le_of_eq ?_) (mul_le_mul_left (le_max_right _ _) _)
    rw [div_mul_eq_mul_div]

end HalfPlane

end Kleinian.Gluing
