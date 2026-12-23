/-
Small energy bounds the curvature of an anti-self-dual connection in a point by the energy.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RadialGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Sup
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.EnergyGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.FirstPart

/-!
# The curvature in a point

An anti-self-dual connection on a ball with curvature at most one is small in the radial gauge, so
its curvature, which solves a linear equation, is bounded in the centre by its mean square.
Rescaling at the maximum of the curvature times a power of the distance to the boundary removes the
bound: it is enough that the energy is small.

## Main results

* `FurtherProofs.PropertyP.exists_curvatureSq_le`: epsilon-regularity, with the energy itself.
-/

open scoped ContDiff Quaternion Topology
open Set MeasureTheory Metric

namespace FurtherProofs.PropertyP

/-- The coordinate fields are a basis with constants one and zero. -/
theorem isFieldBound_single (U : Set (EuclideanSpace ℝ (Fin 4))) :
    IsFieldBound 1 0 (fun j _ => EuclideanSpace.single j 1) U := by
  have h (y : EuclideanSpace ℝ (Fin 4)) : ∑ j, y j • EuclideanSpace.single j (1 : ℝ) = y := by
    ext i
    simp [Pi.single_apply]
  exact ⟨fun _ => contDiff_const, fun _ _ _ => by simp, fun _ _ y => by rw [h, one_mul],
    fun _ _ y => by rw [h, inv_one, one_mul]⟩

/-- **The interior bound for curvature at most one.** -/
theorem exists_curvatureSq_zero_le : ∃ C : ℝ, 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]},
      ContDiffOn ℝ ∞ A (ball 0 1) → (∀ x ∈ ball 0 1, ∀ v, (A x v).re = 0) →
      (∀ x ∈ ball 0 1, selfDualSq A x = 0) → (∀ x ∈ ball 0 1, curvatureSq A x ≤ 1) →
        curvatureSq A 0 ≤ C * ∫ x in ball 0 1, curvatureSq A x := by
  obtain ⟨C, hC0, hC⟩ := isDiracSymbol_deformationSymbol.exists_norm_le_integral one_pos le_rfl 0
    (R := 1 / 2) (by norm_num) (by norm_num) (B := 32) (by norm_num)
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball 0 1 := mem_ball_self one_pos
  refine ⟨4 * C ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2)), ?_,
    fun {A} hA hre hsd hF => ?_⟩
  · have := ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 4))
      (one_half_pos (α := ℝ))).ne' measure_ball_lt_top.ne
    exact mul_pos (by positivity) this
  obtain ⟨u, hu, hu1, hua⟩ := Local.exists_radialGauge hA hre
  set a := Local.gaugeForm u A
  have hA' (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) : ContDiffAt ℝ ∞ A x :=
    hA.contDiffAt (isOpen_ball.mem_nhds hx)
  have hu' (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) : ContDiffAt ℝ ∞ u x :=
    hu.contDiffAt (isOpen_ball.mem_nhds hx)
  have hu0 (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) : u x ≠ 0 :=
    norm_pos_iff.1 ((hu1 x hx).symm ▸ one_pos)
  have ha (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) : ContDiffAt ℝ ∞ a x :=
    Local.contDiffAt_gaugeForm (n := ∞) (hu' x hx) (hu0 x hx) (hA' x hx)
  have hcurv (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      curvatureSq a x = curvatureSq A x := curvatureSq_gaugeForm (hu' x hx) (hu1 x hx) (hA' x hx)
  have hsa (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) : selfDualSq a x = 0 := by
    rw [← hsd x hx]
    have h (i) : selfDual (fun j l => Local.formCurvature a x (EuclideanSpace.single j 1)
        (EuclideanSpace.single l 1)) i = (u x)⁻¹ * selfDual (fun j l => Local.formCurvature A x
          (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) i * u x := by
      simp only [selfDual, a, Local.formCurvature_gaugeForm
        ((hu' x hx).of_le (WithTop.coe_le_coe.2 le_top)) (hu0 x hx) ((hA' x hx).of_le (by simp)),
        mul_add, add_mul]
    simp only [selfDualSq, h, norm_mul, norm_inv, hu1 x hx, inv_one, one_mul, mul_one]
  have hab (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) (k : Fin 4) :
      ‖a x (EuclideanSpace.single k 1)‖ ≤ 4 := by
    refine hua x hx _ _ fun y hy => (norm_formCurvature_le (C := 1) (fun i => ?_) x).trans ?_
    · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (le_trans ?_ ((hF y hy).trans_eq
        (one_pow 2).symm))
      exact (Finset.single_le_sum (f := fun k => ‖Local.formCurvature A y
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun i => ∑ k, ‖Local.formCurvature A y
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    · have := (mem_ball_zero_iff.1 hx).le
      push_cast
      linarith
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let v (x : EuclideanSpace ℝ (Fin 4)) : FormSpace := χ x • firstPart a x
  have hv : ContDiff ℝ 1 v := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · rw [χ.tsupport_eq] at hx
      exact χ.contDiffAt.smul (contDiffAt_firstPart ((ha x (closedBall_subset_ball
        (show (3 / 4 : ℝ) < 1 by norm_num) hx)).of_le (WithTop.coe_le_coe.2 le_top)))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with z hz
      show χ z • firstPart a z = 0
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hva {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ball 0 (1 / 2)) : v =ᶠ[𝓝 x] firstPart a := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    show χ z • firstPart a z = _
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  have h2 : ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h02 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball 0 (1 / 2) := mem_ball_self (by norm_num)
  have key := hC (fun j _ => EuclideanSpace.single j 1) v 0 (isFieldBound_single _) hv 0 le_rfl
    (fun x hx => ?_) 0 (mem_closedBall_self (by norm_num))
  · have hi : IntegrableOn (curvatureSq A) (ball 0 1) := by
      refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
        (ContinuousOn.aestronglyMeasurable (fun x hx =>
          (continuousAt_curvatureSq (hA' x hx)).continuousWithinAt) measurableSet_ball)
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
      rw [Real.norm_of_nonneg (curvatureSq_nonneg A x)]
      exact hF x hx
    have hvi {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : Continuous f) :
        IntegrableOn f (ball 0 (1 / 2)) :=
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set
        ball_subset_closedBall
    have h3 := DiracSystem.sq_integral_mul_le
      (ν := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2)))
      (h := fun _ => 1) (f := fun y => ‖v y‖) (fun _ => zero_le_one) (hvi continuous_const)
      (hvi (continuous_const.mul hv.continuous.norm))
      (hvi (continuous_const.mul (hv.continuous.norm.pow 2)))
    simp only [one_mul, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h3
    have h4 : ∫ y in ball 0 (1 / 2), ‖v y‖ ^ 2 ≤ ∫ y in ball 0 1, curvatureSq A y := by
      refine (setIntegral_mono_on (hvi (hv.continuous.norm.pow 2)) (hi.mono_set h2)
        measurableSet_ball fun y hy => ?_).trans
        (setIntegral_mono_set hi (ae_of_all _ (curvatureSq_nonneg A)) h2.eventuallyLE)
      show ‖v y‖ ^ 2 ≤ _
      rw [(hva hy).eq_of_nhds, ← hcurv y (h2 hy)]
      exact norm_firstPart_sq_le
    rw [zero_add, (hva h02).eq_of_nhds] at key
    rw [← hcurv 0 h0, curvatureSq_eq_norm_firstPart (hsa 0 h0), mul_assoc 4, mul_assoc 4]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖firstPart a 0‖ ^ 2 ≤ (C * ∫ y in ball 0 (1 / 2), ‖v y‖) ^ 2 := by gcongr
      _ = C ^ 2 * (∫ y in ball 0 (1 / 2), ‖v y‖) ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2)) *
          ∫ y in ball 0 1, curvatureSq A y) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_left h4 measureReal_nonneg)
      _ = _ := (mul_assoc _ _ _).symm
  · have h3 : ∀ᶠ y in 𝓝 x, selfDualSq a y = 0 := by
      filter_upwards [isOpen_ball.mem_nhds (h2 hx)] with y hy using hsa y hy
    rw [(hva hx).fderiv_eq, (hva hx).eq_of_nhds, sum_deformationSymbol_firstPart
      ((ha x (h2 hx)).of_le (WithTop.coe_le_coe.2 le_top)) h3, norm_neg, add_zero]
    refine (norm_sum_le_of_le (n := fun _ => 8 * ‖firstPart a x‖) _ fun k _ => ?_).trans_eq ?_
    · rw [isDiracSymbol_deformationSymbol.norm_map]
      refine (norm_lie_toLp_le _ _).trans ?_
      have := hab x (h2 hx) k
      gcongr
      linarith
    · simp
      ring

/-- The interior bound on balls of any radius. -/
theorem exists_curvatureSq_centre_le : ∃ C : ℝ, 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {c : EuclideanSpace ℝ (Fin 4)} {s : ℝ}, 0 < s → ContDiffOn ℝ ∞ A (ball c s) →
      (∀ x ∈ ball c s, ∀ v, (A x v).re = 0) → (∀ x ∈ ball c s, selfDualSq A x = 0) →
      (∀ x ∈ ball c s, s ^ 4 * curvatureSq A x ≤ 1) →
        s ^ 4 * curvatureSq A c ≤ C * ∫ x in ball c s, curvatureSq A x := by
  obtain ⟨C, hC0, hC⟩ := exists_curvatureSq_zero_le
  refine ⟨C, hC0, fun {A c s} hs hA hre hsd hF => ?_⟩
  have hmem {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 1) : c + s • y ∈ ball c s := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs (mem_ball_zero_iff.1 hy)
  have hA' {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 1) : ContDiffAt ℝ ∞ A (c + s • y) :=
    hA.contDiffAt (isOpen_ball.mem_nhds (hmem hy))
  have hA1 {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 1) : DifferentiableAt ℝ A (c + s • y) :=
    (hA' hy).differentiableAt (by simp)
  have key := hC (A := rescale c s A) (fun y hy => (contDiffAt_rescale (hA' hy)).contDiffWithinAt)
    (fun y hy v => ?_) (fun y hy => ?_) fun y hy => ?_
  · have h1 := Measure.setIntegral_comp_smul_of_pos (E := EuclideanSpace ℝ (Fin 4)) volume
      (fun x => curvatureSq A (c + x)) (ball 0 1) hs
    have h2 := (measurePreserving_add_left volume c).setIntegral_preimage_emb
      (Homeomorph.addLeft c).measurableEmbedding (curvatureSq A) (ball c s)
    rw [preimage_add_left_ball, neg_add_cancel] at h2
    rw [smul_unitBall_of_pos hs, finrank_euclideanSpace_fin, h2, smul_eq_mul] at h1
    rw [setIntegral_congr_fun measurableSet_ball fun y hy => curvatureSq_rescale (hA1 hy),
      integral_const_mul, h1, mul_inv_cancel_left₀ (by positivity),
      curvatureSq_rescale (hA1 (mem_ball_self one_pos)), smul_zero, add_zero] at key
    exact key
  · simp [rescale, hre _ (hmem hy)]
  · rw [selfDualSq_rescale (hA1 hy), hsd _ (hmem hy), mul_zero]
  · rw [curvatureSq_rescale (hA1 hy)]
    exact hF _ (hmem hy)

/-- **Epsilon-regularity.**  Small energy on a ball bounds the curvature of an anti-self-dual
connection in the centre by the energy. -/
theorem exists_curvatureSq_le : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {c : EuclideanSpace ℝ (Fin 4)} {R : ℝ}, 0 < R → ContDiffOn ℝ ∞ A (closedBall c R) →
      (∀ x ∈ closedBall c R, ∀ v, (A x v).re = 0) → (∀ x ∈ ball c R, selfDualSq A x = 0) →
      ∫ x in ball c R, curvatureSq A x ≤ ε →
        R ^ 4 * curvatureSq A c ≤ C * ∫ x in ball c R, curvatureSq A x := by
  obtain ⟨C, hC0, hC⟩ := exists_curvatureSq_centre_le
  refine ⟨1 / (32 * C), 256 * C, by positivity, by positivity,
    fun {A c R} hR hA hre hsd hE => ?_⟩
  have hi := integrableOn_curvatureSq hR hA
  have hE0 : 0 ≤ ∫ x in ball c R, curvatureSq A x := integral_nonneg (curvatureSq_nonneg A)
  generalize hE' : ∫ x in ball c R, curvatureSq A x = E at hE hE0 ⊢
  have hA' (x) (hx : x ∈ ball c R) : ContDiffAt ℝ ∞ A x :=
    hA.contDiffAt (closedBall_mem_nhds_of_mem hx)
  have hsub : closedBall c (R / 2) ⊆ ball c R := closedBall_subset_ball (by linarith)
  let q (x : EuclideanSpace ℝ (Fin 4)) : ℝ := (R / 2 - dist x c) ^ 4 * curvatureSq A x
  have hq : ContinuousOn q (closedBall c (R / 2)) :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow 4).continuousOn.mul
      fun x hx => (continuousAt_curvatureSq (hA' x (hsub hx))).continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall c (R / 2)).exists_isMaxOn
    ⟨c, mem_closedBall_self (by linarith)⟩ hq
  set d := R / 2 - dist x c with hd'
  set M := curvatureSq A x
  have hM0 : 0 ≤ M := curvatureSq_nonneg A x
  have hd0 : 0 ≤ d := sub_nonneg.2 (mem_closedBall.1 hx)
  have hc : R ^ 4 * curvatureSq A c ≤ 16 * (d ^ 4 * M) := by
    have h1 : q c ≤ d ^ 4 * M := hmax (mem_closedBall_self (by linarith))
    have h2 : q c = R ^ 4 * curvatureSq A c / 16 := by
      simp only [q, dist_self]
      ring
    linarith
  suffices h : d ^ 4 * M ≤ 16 * C * E by linarith
  rcases hd0.eq_or_lt with hd | hd
  · rw [← hd]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  -- the bound on a ball about `x`
  have key {s : ℝ} (hs : 0 < s) (hsd' : s ≤ d / 2) (hsM : s ^ 4 * (16 * M) ≤ 1) :
      s ^ 4 * M ≤ C * E := by
    have hdist {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball x s) : d / 2 ≤ R / 2 - dist y c := by
      linarith [dist_triangle y x c, mem_ball.1 hy]
    have h1 : ball x s ⊆ ball c R := fun y hy => by
      rw [mem_ball]
      linarith [hdist hy]
    have h2 (y) (hy : y ∈ ball x s) : curvatureSq A y ≤ 16 * M := by
      have h3 : q y ≤ d ^ 4 * M := hmax (mem_closedBall.2 (by linarith [hdist hy]))
      have h4 : (d / 2) ^ 4 * curvatureSq A y ≤ q y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hdist hy) 4)
          (curvatureSq_nonneg A y)
      exact le_of_mul_le_mul_left (by linarith) (pow_pos hd 4)
    refine (hC hs (fun y hy => (hA' y (h1 hy)).contDiffWithinAt)
      (fun y hy => hre y (ball_subset_closedBall (h1 hy))) (fun y hy => hsd y (h1 hy))
      fun y hy => (mul_le_mul_of_nonneg_left (h2 y hy) (by positivity)).trans hsM).trans ?_
    rw [← hE']
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi (ae_of_all _ (curvatureSq_nonneg A)) h1.eventuallyLE) hC0.le
  rcases le_or_gt (d ^ 4 * M) 1 with h | h
  · have := key (half_pos hd) le_rfl (by linarith)
    linarith
  · have hM : 0 < M := hM0.lt_of_ne fun h0 => by
      rw [← h0, mul_zero] at h
      linarith
    have h1 : √(1 / (4 * √M)) ^ 4 = 1 / (16 * M) := by
      rw [show √(1 / (4 * √M)) ^ 4 = (√(1 / (4 * √M)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt hM0]
      norm_num
    have h2 := key (s := √(1 / (4 * √M))) (by positivity) ?_ ?_
    · rw [h1, one_div_mul_eq_div, div_mul_cancel_right₀ hM.ne'] at h2
      have h3 : C * E ≤ C * (1 / (32 * C)) := by gcongr
      have h4 : C * (1 / (32 * C)) = 1 / 32 := by field_simp
      norm_num at h2
      linarith
    · refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) four_ne_zero).1 ?_
      rw [h1, div_le_iff₀ (by positivity)]
      linarith
    · rw [h1, one_div_mul_cancel (by positivity)]

end FurtherProofs.PropertyP
