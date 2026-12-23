/-
The perturbed Chern-Simons-Dirac functional along bounded solutions, in the mean over the time.
-/
import Canon.Lemmas.Analysis.SmoothFamilyContinuousMap
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Tangent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy

/-!
# The functional in the mean

A solution on a cylinder which stays near a fixed pair, in whatever gauge, has slices whose
functional is bounded in the mean over intervals of length one.  By the equations the functional is
a bounded function plus the derivative of a bounded one: of the square of the spinor and of the part
of the one-form orthogonal to the gradients.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_abs_integral_functional_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer Manifold.FrameHodge

noncomputable section

namespace FurtherProofs.MonopoleKnot

open SeibergWitten (direction direction_sq_add_sq_add_sq isFiniteMeasure_frameVolume quadratic
  spinorSMul)

section Form

/-- The projection to the complement of a subspace. -/
private theorem exists_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Submodule ℝ H) : ∃ P : H →L[ℝ] H, (∀ v, ‖P v‖ ≤ ‖v‖) ∧
      (∀ v, 0 ≤ ⟪P v, v⟫) ∧ (∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫) ∧ (∀ v ∈ Sᗮ, P v = v) ∧
        ∀ v ∈ S, P v = 0 :=
  ⟨Sᗮ.starProjection, Sᗮ.norm_starProjection_apply_le, Sᗮ.re_inner_starProjection_nonneg,
    Sᗮ.inner_starProjection_left_eq_right, fun _ => Submodule.starProjection_eq_self_iff.2,
    fun _ hv => (Submodule.starProjection_apply_eq_zero_iff _).2 (S.le_orthogonal_orthogonal hv)⟩

/-- The derivative of a symmetric form along a path. -/
private theorem hasDerivAt_form {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v) {A : ℝ → V} {A' : V} {t : ℝ}
    (hA : HasDerivAt A A' t) : HasDerivAt (fun s => B (A s) (A s)) (2 * B (A t) A') t := by
  refine ((B.hasFDerivAt.comp_hasDerivAt t hA).clm_apply hA).congr_deriv ?_
  rw [hB A', two_mul]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The curvature is that of the base connection plus the exterior derivative of the form. -/
private theorem starCurvature_eq (u : (x : Y) → TangentSpace (𝓡 3) x) (a : Y → Fin 3 → ℝ) (y : Y)
    (k : Fin 3) : starCurvature he u a y k =
      frameCurl he (fun i y => a y i) k y + starCurvature he u 0 y k := by
  have h (i : Fin 3) : frameDeriv e i (fun _ : Y => (0 : ℝ)) y = 0 := frameDeriv_fun_const e i 0 y
  simp only [starCurvature, SeibergWitten.curvature, frameCurl, h, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero]
  ring

/-- The scalar product of the parts of two one-forms orthogonal to the gradients. -/
private theorem exists_coexact_form : ∃ B : C(Y, Fin 3 → ℝ) →L[ℝ] C(Y, Fin 3 → ℝ) →L[ℝ] ℝ,
    (∀ b, 0 ≤ B b b) ∧ (∀ b c, B b c = B c b) ∧ (∀ b c, |B b c| ≤
      √(∫ y, ∑ k, b y k ^ 2 ∂frameVolume e) * √(∫ y, ∑ k, c y k ^ 2 ∂frameVolume e)) ∧
    (∀ b c d : C(Y, Fin 3 → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c →
      (∀ y k, d y k = frameCurl he (fun i y => c y i) k y) →
        B b d = ∫ y, ∑ k, b y k * d y k ∂frameVolume e) ∧
    ∀ (b d : C(Y, Fin 3 → ℝ)) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
      (∀ y k, d y k = frameDeriv e k f y) → B b d = 0 := by
  have := isFiniteMeasure_frameVolume he
  set V := EuclideanSpace ℝ (Fin 3)
  obtain ⟨ι, hinner⟩ : ∃ ι : C(Y, Fin 3 → ℝ) →L[ℝ] Lp V 2 (frameVolume e), ∀ b c,
      ⟪ι b, ι c⟫ = ∫ y, ∑ k, b y k * c y k ∂frameVolume e := by
    set j : C(Y, Fin 3 → ℝ) →L[ℝ] C(Y, V) := ContinuousLinearMap.compLeftContinuous ℝ Y
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
    refine ⟨(ContinuousMap.toLp 2 (frameVolume e) ℝ).comp j, fun b c => ?_⟩
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (frameVolume e) (j b),
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (frameVolume e) (j c)] with y h1 h2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hnorm (b : C(Y, Fin 3 → ℝ)) : ‖ι b‖ = √(∫ y, ∑ k, b y k ^ 2 ∂frameVolume e) := by
    rw [← Real.sqrt_sq (norm_nonneg (ι b)), ← real_inner_self_eq_norm_sq, hinner]
    simp only [sq]
  -- the projection to the complement of the gradients
  obtain ⟨P, hP1, hP0, hsymm, hPb, hPd⟩ := exists_projection (Submodule.span ℝ
    {w : Lp V 2 (frameVolume e) | ∃ (f : Y → ℝ) (b : C(Y, Fin 3 → ℝ)), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      (∀ y k, b y k = frameDeriv e k f y) ∧ w = ι b})
  obtain ⟨B, hB⟩ : ∃ B : C(Y, Fin 3 → ℝ) →L[ℝ] C(Y, Fin 3 → ℝ) →L[ℝ] ℝ,
      ∀ b c, B b c = ⟪P (ι b), ι c⟫ := ⟨(innerSL ℝ).bilinearComp (P.comp ι) ι, fun _ _ => rfl⟩
  refine ⟨B, fun b => (hP0 _).trans_eq (hB b b).symm, fun b c => ?_, fun b c => ?_,
    fun b c d hc hd => ?_, fun b d f hf hd => ?_⟩
  · rw [hB, hB, hsymm, real_inner_comm]
  · rw [hB, ← hnorm, ← hnorm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hP1 _) (norm_nonneg _))
  · rw [hB, hsymm, hPb, hinner]
    refine (Submodule.mem_orthogonal' _ _).2 fun w hw => ?_
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f, b, hf, hb, rfl⟩ := hw
      rw [hinner, ← integral_sum_frameCurl_mul_eq_zero he hc (contMDiff_frameDeriv_pi he hf)
        fun k y => frameCurl_frameDeriv he hf k y]
      exact integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun k _ => by rw [hb, hd])
    | zero => exact inner_zero_right _
    | add v w _ _ hv hw => rw [inner_add_right, hv, hw, add_zero]
    | smul s v _ hv => rw [inner_smul_right, hv, mul_zero]
  · rw [hB, hsymm, hPd _ (Submodule.subset_span ⟨f, d, hf, hd, rfl⟩), inner_zero_right]

/-- The square of the part of the form `a t` orthogonal to the gradients has the derivative
`-2 ∫ a ∧ da`, up to a term bounded by the distance `r` of the velocity from `-*da - df`. -/
private theorem exists_hasDerivAt_coexact {a : ℝ → Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2) :
    ∃ G : ℝ → ℝ, (∀ t, 0 ≤ G t ∧ G t ≤ ∫ y, ∑ k, a t y k ^ 2 ∂frameVolume e) ∧
      ∀ (t : ℝ) (f : Y → ℝ) (r : Y → Fin 3 → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
        (∀ y k, r y k = deriv (fun s => a s y k) t + frameCurl he (fun i y => a t y i) k y +
          frameDeriv e k f y) →
        ∃ G', HasDerivAt G G' t ∧
          |G' + 2 * ∫ y, ∑ k, a t y k * frameCurl he (fun i y => a t y i) k y ∂frameVolume e| ≤
            2 * (√(∫ y, ∑ k, a t y k ^ 2 ∂frameVolume e) *
              √(∫ y, ∑ k, r y k ^ 2 ∂frameVolume e)) := by
  obtain ⟨B, hB0, hsymm, hB, hBb, hBd⟩ := exists_coexact_form he
  have ha' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y =>
      deriv (fun s => a s p.2) p.1 := contMDiff_deriv_family ha
  let A : C(ℝ, C(Y, Fin 3 → ℝ)) := ContinuousMap.curry ⟨_, ha.continuous⟩
  let A' : C(ℝ, C(Y, Fin 3 → ℝ)) := ContinuousMap.curry ⟨_, ha'.continuous⟩
  have hd (t : ℝ) (y : Y) : HasDerivAt (fun s => a s y) (deriv (fun s => a s y) t) t :=
    ((ha.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t).hasDerivAt
  have hA (t : ℝ) : HasDerivAt A (A' t) t :=
    ContinuousMap.hasDerivAt_of_hasDerivAt_apply A'.continuous hd t
  refine ⟨fun t => B (A t) (A t), fun t => ⟨hB0 _, ?_⟩, fun t f r hf hr =>
    ⟨_, hasDerivAt_form hsymm (hA t), ?_⟩⟩
  · refine (le_abs_self _).trans ((hB _ _).trans_eq (Real.mul_self_sqrt ?_))
    exact integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hat : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a t) :=
    ha.comp (contMDiff_const.prodMk contMDiff_id)
  -- the three parts of the velocity
  set b : C(Y, Fin 3 → ℝ) := ⟨_, (contMDiff_frameCurl_pi he hat).continuous⟩
  set d : C(Y, Fin 3 → ℝ) := ⟨_, (contMDiff_frameDeriv_pi he hf).continuous⟩
  have h1 := hB (A t) (A' t + b + d)
  rw [map_add, map_add, hBd _ d f hf fun _ _ => rfl, add_zero, hBb _ (A t) b hat fun _ _ => rfl]
    at h1
  have h2 : ∫ y, ∑ k, (A' t + b + d) y k ^ 2 ∂frameVolume e =
      ∫ y, ∑ k, r y k ^ 2 ∂frameVolume e :=
    integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun k _ => by
      rw [hr, (hasDerivAt_pi.1 (hd t y) k).deriv]
      rfl)
  rw [h2] at h1
  rw [← mul_add, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left h1 two_pos.le

end Form

/-- The integral of a function which is nearly the derivative of a bounded function. -/
private theorem abs_integral_le {F E : ℝ → ℝ} (hF : Continuous F) {s B C : ℝ}
    (hE : ∀ t ∈ Icc s (s + 1), |E t| ≤ B ∧ ∃ E', HasDerivAt E E' t ∧ |F t - E'| ≤ C) :
    |∫ t in s..(s + 1), F t| ≤ C + 2 * B := by
  have h (t : ℝ) (ht : t ∈ Icc s (s + 1)) : ∃ r,
      HasDerivAt (fun t => (∫ τ in s..t, F τ) - E t) r t ∧ ‖r‖ ≤ C := by
    obtain ⟨-, E', h1, h2⟩ := hE t ht
    exact ⟨_, (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).sub h1, h2⟩
  choose! r hr hC using h
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hr t ht).hasDerivWithinAt)
    (fun t ht => hC t (Ico_subset_Icc_self ht)) (s + 1) (right_mem_Icc.2 (by linarith))
  have h2 := abs_le.1 (hE s (left_mem_Icc.2 (by linarith))).1
  have h3 := abs_le.1 (hE (s + 1) (right_mem_Icc.2 (by linarith))).1
  rw [intervalIntegral.integral_same, add_sub_cancel_left, mul_one, Real.norm_eq_abs, abs_le] at h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

namespace SliceDatum

variable (D : SliceDatum)

/-- The perturbed functional is bounded in the mean along bounded solutions. -/
private theorem exists_bound (R : ℝ) : ∃ C, ∀ (c : ℝ → D.Slice → ℝ)
    (z : ℝ → MonopoleFloer.Field D.Slice) (s : ℝ),
      (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => c p.1 p.2) →
      IsSmoothFamily z → (∀ t ∈ Icc s (s + 1),
        timeDeriv 1 z t + gradient D.isLocalFrameOn D.field D.perturbation (z t) +
          orbitDirection D.isLocalFrameOn D.field (z t) (c t) = 0) →
      (∀ t ∈ Icc s (s + 1), ∀ y, ‖(z t).1 y‖ ≤ R ∧ ‖(z t).2 y‖ ≤ R) →
      |∫ t in s..(s + 1), D.functional (z t)| ≤ C := by
  set μ := frameVolume D.frame
  have he := D.isLocalFrameOn
  have := isFiniteMeasure_frameVolume he
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨B, hB⟩ := D.isTame.linear_bound
  have hf : IsGradientOf D.frame D.isTame.exists_gradient.choose D.perturbation :=
    D.isTame.exists_gradient.choose_spec.2
  set f := D.isTame.exists_gradient.choose
  set v := μ.real univ
  set M := 2 * |R| * √v
  set Q := |B| * (M + 1)
  set F₀ : MonopoleFloer.Field D.Slice := (starCurvature he D.field 0, 0)
  have hroot {g : D.Slice → ℝ} (h0 : ∀ y, 0 ≤ g y) (hg : ∀ y, g y ≤ 4 * R ^ 2) :
      √(∫ y, g y ∂μ) ≤ M := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (integral_mono_of_nonneg (ae_of_all _ h0)
      (integrable_const _) (ae_of_all _ hg)).trans_eq ?_⟩
    rw [integral_const, smul_eq_mul, mul_pow, mul_pow, sq_abs, Real.sq_sqrt measureReal_nonneg]
    ring
  have hsum {a : Fin 3 → ℝ} (ha : ‖a‖ ≤ R) : ∑ k, a k ^ 2 ≤ 3 * R ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (R ^ 2) fun k _ => sq_le_sq' ?_ ?_).trans_eq (by simp)
    · exact (abs_le.1 ((norm_le_pi_norm a k).trans ha)).1
    · exact (abs_le.1 ((norm_le_pi_norm a k).trans ha)).2
  have hR {q : ℍ[ℝ]} (hq : ‖q‖ ≤ R) : ‖q‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
  -- bounded pairs
  have hbound {w : MonopoleFloer.Field D.Slice} (hw : IsSmoothField w)
      (h : ∀ y, ‖w.1 y‖ ≤ R ∧ ‖w.2 y‖ ≤ R) :
      fieldNorm D.frame 0 w ≤ M ∧ fieldNorm D.frame 0 (D.perturbation w) ≤ Q := by
    constructor
    · rw [← Real.sqrt_sq (show 0 ≤ fieldNorm D.frame 0 w from Real.sqrt_nonneg _),
        fieldNorm_zero_sq]
      exact hroot (fun y => by positivity) fun y => by linarith [hsum (h y).1, hR (h y).2]
    · refine (hB w hw).trans (mul_le_mul (le_abs_self _) (add_le_add_left (hroot
        (fun y => sq_nonneg _) fun y => ?_) _) (by positivity) (abs_nonneg _))
      linarith [hR (h y).2, sq_nonneg R]
  have hfb {w : MonopoleFloer.Field D.Slice} (hw : IsSmoothField w)
      (h : ∀ y, ‖w.1 y‖ ≤ R ∧ ‖w.2 y‖ ≤ R) : |f w| ≤ |f 0| + Q * M := by
    have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := Q * M)
      (fun r _ => (hf.hasDerivAt_line h0 hw r).hasDerivWithinAt) fun r hr => by
        have h2 : IsSmoothField (0 + r • w) := isSmoothField_add_smul h0 hw r
        have h3 (y : D.Slice) : ‖(0 + r • w).1 y‖ ≤ R ∧ ‖(0 + r • w).2 y‖ ≤ R := by
          rw [zero_add, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.smul_apply, norm_smul,
            norm_smul, Real.norm_of_nonneg hr.1]
          exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans (h y).1,
            (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans (h y).2⟩
        exact (abs_fieldInner_le he (isSmoothField_apply D.isTame.smooth h2) hw).trans
          (mul_le_mul (hbound h2 h3).2 (hbound hw h).1 (Real.sqrt_nonneg _) (by positivity))
    simp only [one_smul, zero_smul, zero_add, Real.norm_eq_abs] at h1
    linarith [abs_sub_abs_le_abs_sub (f w) (f 0)]
  set N := √(3 * (R ^ 4 * v + Q ^ 2 + ∫ y, ∑ k, F₀.1 y k ^ 2 ∂μ))
  refine ⟨M * N / 8 + M * Q / 2 + M * fieldNorm D.frame 0 F₀ + (|f 0| + Q * M) + 2 * M ^ 2,
    fun c z s hc hz h hzR => ?_⟩
  obtain ⟨G, hG, hG'⟩ := exists_hasDerivAt_coexact he (a := fun t => (z t).1) hz.1
  set w : ℝ → MonopoleFloer.Field D.Slice := fun t => (0, (z t).2)
  have hw : IsSmoothFamily w := ⟨contMDiff_const, hz.2⟩
  have hF : Continuous fun t => D.functional (z t) := continuous_iff_continuousAt.2 fun t =>
    (D.isGradientOf_functional.hasDerivAt_comp he (isSmoothMap_gradient hdir D.isTame.smooth)
      hz t).continuousAt
  refine abs_integral_le hF (E := fun t => -(1 / 4) * fieldInner D.frame (w t) (w t) - 1 / 16 * G t)
    fun t ht => ?_
  have hzt := isSmoothField_slice hz t
  have hwt := isSmoothField_slice hw t
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hzR t ht (Classical.arbitrary _)).1
  have hwR : fieldNorm D.frame 0 (w t) ≤ M :=
    (hbound hwt fun y => ⟨norm_zero.trans_le hR0, (hzR t ht y).2⟩).1
  have haR : √(∫ y, ∑ k, (z t).1 y k ^ 2 ∂μ) ≤ M := hroot (fun y => Finset.sum_nonneg
    fun k _ => sq_nonneg _) fun y => by linarith [hsum (hzR t ht y).1, sq_nonneg R]
  constructor
  · have h1 := (abs_fieldInner_le he hwt hwt).trans (mul_le_mul hwR hwR (Real.sqrt_nonneg _)
      (by positivity))
    have h2 := (hG t).2.trans (Real.sqrt_le_iff.1 haR).2
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [(hG t).1]
  have hct : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c t) := hc.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨G', h1, h2⟩ := hG' t (fun y => -2 * c t y) (fun y k => _) (contMDiff_const.mul hct)
    fun y k => rfl
  refine ⟨_, ((hasDerivAt_fieldInner_path he hw hw t).const_mul _).sub (h1.const_mul _), ?_⟩
  -- the equation
  have hsnd (y : D.Slice) : diracOperator he D.field (z t).1 (z t).2 y =
      -(timeDeriv 1 z t).2 y - (D.perturbation (z t)).2 y -
        c t y • spinorSMul (direction he D.field y) Complex.I ((z t).2 y) := by
    have h3 : (timeDeriv 1 z t).2 y + (diracOperator he D.field (z t).1 (z t).2 y +
        (D.perturbation (z t)).2 y) + c t y • spinorSMul
          (direction he D.field y) Complex.I ((z t).2 y) = 0 :=
      congrFun (congrArg Prod.snd (h t ht)) y
    rw [← sub_eq_zero, ← h3]
    abel
  have hfst (y : D.Slice) (k : Fin 3) : deriv (fun s => (z s).1 y k) t +
      frameCurl he (fun i y => (z t).1 y i) k y + frameDeriv D.frame k (fun y => -2 * c t y) y =
        2 * (quadratic (direction he D.field y) ((z t).2 y)
          (Pi.single k 1)).im - (D.perturbation (z t)).1 y k - F₀.1 y k := by
    have h3 : (timeDeriv 1 z t).1 y k + (starCurvature he D.field (z t).1 y k -
        2 * (quadratic (direction he D.field y) ((z t).2 y)
          (Pi.single k 1)).im + (D.perturbation (z t)).1 y k) +
            -2 * frameDeriv D.frame k (c t) y = 0 :=
      congrFun (congrFun (congrArg Prod.fst (h t ht)) y) k
    have h4 : frameDeriv D.frame k (fun y => -2 * c t y) y = -2 * frameDeriv D.frame k (c t) y :=
      frameDeriv_clm_apply D.frame k ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        (hct.mdifferentiableAt (by simp))
    rw [starCurvature_eq] at h3
    rw [h4, (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hz t y).1 k).deriv]
    linear_combination h3
  set X := ∫ y, ∑ k, (z t).1 y k * frameCurl he (fun i y => (z t).1 y i) k y ∂μ with hX
  have hwt' := isSmoothField_slice (isSmoothFamily_timeDeriv hw 1) t
  have hqt := isSmoothField_apply D.isTame.smooth hzt
  have ha : IsSmoothField ((z t).1, (0 : D.Slice → ℍ[ℝ])) := ⟨hzt.1, contMDiff_const⟩
  have hF₀ : IsSmoothField F₀ := ⟨contMDiff_pi_space.2 fun k => (contMDiff_starCurvature_family
    (P := ℝ) he hdir (z := fun _ => 0) ⟨contMDiff_const, contMDiff_const⟩ k).comp
      (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id), contMDiff_const⟩
  have hfun : D.functional (z t) = -(1 / 2) * fieldInner D.frame (w t) (timeDeriv 1 w t) +
      -(1 / 2) * fieldInner D.frame (w t) (D.perturbation (z t)) + 1 / 8 * X +
        fieldInner D.frame ((z t).1, 0) F₀ + f (z t) := by
    have i1 := (integrable_frameVolume he (continuous_fieldInner hwt hwt')).const_mul (-(1 / 2))
    have i2 := (integrable_frameVolume he (continuous_fieldInner hwt hqt)).const_mul (-(1 / 2))
    have i3 : Integrable (fun y => 1 / 8 * ∑ k, (z t).1 y k *
        frameCurl he (fun i y => (z t).1 y i) k y) μ :=
      (integrable_frameVolume he (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp
        hzt.1.continuous).mul ((continuous_apply k).comp
          (contMDiff_frameCurl_pi he hzt.1).continuous))).const_mul _
    have i4 := integrable_frameVolume he (continuous_fieldInner ha hF₀)
    refine congrArg (· + f (z t)) ((chernSimonsDirac_eq he D.field hzt).trans ((integral_congr_ae
      (ae_of_all _ fun y => ?_)).trans ((integral_add ((i1.add i2).add i3) i4).trans
        (congrArg (· + _) ((integral_add (i1.add i2) i3).trans (congrArg₂ (· + ·)
          ((integral_add i1 i2).trans (congrArg₂ (· + ·) (integral_const_mul _ _)
            (integral_const_mul _ _))) (integral_const_mul _ _)))))))
    have h3 : ⟪(z t).2 y, diracOperator he D.field (z t).1 (z t).2 y⟫ =
        -⟪(z t).2 y, (timeDeriv 1 w t).2 y⟫ - ⟪(z t).2 y, (D.perturbation (z t)).2 y⟫ := by
      rw [hsnd, inner_sub_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
        inner_spinorSMul_I, mul_zero, sub_zero]
      rfl
    simp only [functionalDensity, h3, w, F₀, Pi.add_apply, Pi.zero_apply, zero_mul, inner_zero_left,
      starCurvature_eq he D.field (z t).1, Fin.sum_univ_three]
    ring
  -- the bounds
  have hsymm : fieldInner D.frame (timeDeriv 1 w t) (w t) =
      fieldInner D.frame (w t) (timeDeriv 1 w t) := by
    simp only [fieldInner, real_inner_comm, mul_comm]
  have hqR := (hbound hzt (hzR t ht)).2
  have b1 := (abs_fieldInner_le he hwt hqt).trans (mul_le_mul hwR hqR (Real.sqrt_nonneg _)
    (by positivity))
  have b2 := (abs_fieldInner_le he ha hF₀).trans (mul_le_mul_of_nonneg_right
    (hbound ha fun y => ⟨(hzR t ht y).1, norm_zero.trans_le hR0⟩).1 (Real.sqrt_nonneg _))
  have b3 := hfb hzt (hzR t ht)
  have b4 : |G' + 2 * X| ≤ 2 * (M * N) := by
    refine h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul haR ?_ (Real.sqrt_nonneg _)
      (by positivity)) two_pos.le)
    simp only [hfst]
    have i1 : Integrable (fun y => ‖(D.perturbation (z t)).2 y‖ ^ 2 +
        ∑ k, (D.perturbation (z t)).1 y k ^ 2) μ :=
      integrable_frameVolume he ((hqt.2.continuous.norm.pow 2).add
        (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hqt.1.continuous).pow 2))
    have i2 : Integrable (fun y => ∑ k, F₀.1 y k ^ 2) μ := integrable_frameVolume he
      (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hF₀.1.continuous).pow 2)
    have h3 : fieldNorm D.frame 0 (D.perturbation (z t)) ^ 2 ≤ Q ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hqR 2
    refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg
      fun k _ => sq_nonneg _) ((((integrable_const (R ^ 4)).add i1).add i2).const_mul 3)
        (ae_of_all _ fun y => ?_)).trans ?_)
    · have h4 := SeibergWitten.sum_cliffordCLM_sq (direction_sq_add_sq_add_sq he
        D.field (D.field_ne_zero y)) ((z t).2 y)
      have h5 : ‖(z t).2 y‖ ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hzR t ht y).2 4
      simp only [SeibergWitten.im_quadratic_eq_cliffordCLM, Pi.add_apply]
      rw [← h4] at h5
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add h5
        (le_add_of_nonneg_left (sq_nonneg _))) _) zero_le_three)
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      set p := SeibergWitten.cliffordCLM k ((z t).2 y) ((z t).2 y * _)
      set q := (D.perturbation (z t)).1 y k
      linarith [sq_nonneg (p - q), sq_nonneg (p - F₀.1 y k), sq_nonneg (q - F₀.1 y k)]
    · rw [integral_const_mul, integral_add' ((integrable_const _).add i1) i2,
        integral_add' (integrable_const _) i1, ← fieldNorm_zero_sq, integral_const, smul_eq_mul,
        mul_comm v]
      linarith
  rw [hfun, hsymm]
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> linarith

/-- **The functional is bounded in the mean** along solutions which stay near a pair, in any
gauge. -/
theorem exists_abs_integral_functional_le {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (K : ℝ) : ∃ C, ∀ (c : ℝ → D.Slice → ℝ) (z : ℝ → MonopoleFloer.Field D.Slice) (s : ℝ),
      (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => c p.1 p.2) →
      IsSmoothFamily z → (∀ t ∈ Icc s (s + 1),
        timeDeriv 1 z t + gradient D.isLocalFrameOn D.field D.perturbation (z t) +
          orbitDirection D.isLocalFrameOn D.field (z t) (c t) = 0) →
      (∀ t ∈ Icc s (s + 1), ∀ y, ‖(z t - x).1 y‖ ≤ K ∧ ‖(z t - x).2 y‖ ≤ K) →
      |∫ t in s..(s + 1), D.functional (z t)| ≤ C := by
  obtain ⟨R₁, h₁⟩ := hx.1.continuous.bounded_above_of_compact_support (.of_compactSpace _)
  obtain ⟨R₂, h₂⟩ := hx.2.continuous.bounded_above_of_compact_support (.of_compactSpace _)
  obtain ⟨C, hC⟩ := D.exists_bound (K + max R₁ R₂)
  refine ⟨C, fun c z s hc hz h hK => hC c z s hc hz h fun t ht y => ?_⟩
  exact ⟨(norm_le_norm_sub_add _ (x.1 y)).trans (add_le_add (hK t ht y).1
      ((h₁ y).trans (le_max_left _ _))), (norm_le_norm_sub_add _ (x.2 y)).trans (add_le_add
        (hK t ht y).2 ((h₂ y).trans (le_max_right _ _)))⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
