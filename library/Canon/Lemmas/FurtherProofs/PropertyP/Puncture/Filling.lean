/-
Filling a puncture in any scale.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.FillError

/-!
# Filling a puncture

A connection form is given off a small ball about `c`, with small curvature on the ball of radius
`8 * r` and bounded self-dual part there.  There is a gauge off `c` in which the form, cut off on
the ball of radius `r`, is smooth; its curvature is that of the given form, cut off, up to an error
which is small in `L^p` for `p ≤ 5 / 2`.

## Main results

* `FurtherProofs.PropertyP.exists_filling`: the form in the gauge, cut off, and the error of its
  curvature.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Quaternion Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {c : EuclideanSpace ℝ (Fin 4)} {r s : ℝ}

/-- Lebesgue measure on a set in rescaled coordinates. -/
theorem restrict_eq_smul_map (c : EuclideanSpace ℝ (Fin 4)) (hs : 0 < s)
    (S : Set (EuclideanSpace ℝ (Fin 4))) : volume.restrict S = ENNReal.ofReal (s ^ 4) •
      (volume.restrict ((fun y => c + s • y) ⁻¹' S)).map (fun y => c + s • y) := by
  have h1 := ((Homeomorph.smulOfNeZero s hs.ne').trans
    (Homeomorph.addLeft c)).measurableEmbedding.restrict_map volume S
  have h2 : (volume : Measure (EuclideanSpace ℝ (Fin 4))).map (fun y => c + s • y) =
      ENNReal.ofReal (s ^ 4)⁻¹ • volume := by
    have h3 := Measure.map_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))))
      (measurable_const_add c) (measurable_const_smul s)
    rw [Function.comp_def] at h3
    rw [← h3, Measure.map_addHaar_smul _ hs.ne', finrank_euclideanSpace_fin, Measure.map_smul,
      map_add_left_eq_self, abs_of_pos (by positivity)]
  have h4 : ⇑((Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addLeft c)) =
      fun y : EuclideanSpace ℝ (Fin 4) => c + s • y := rfl
  rw [h4, h2, Measure.restrict_smul] at h1
  rw [← h1, smul_smul, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_smul]

theorem setLIntegral_eq_rescale (c : EuclideanSpace ℝ (Fin 4)) (hs : 0 < s)
    (S : Set (EuclideanSpace ℝ (Fin 4))) (f : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞) :
    ∫⁻ x in S, f x =
      ENNReal.ofReal (s ^ 4) * ∫⁻ y in (fun y => c + s • y) ⁻¹' S, f (c + s • y) := by
  rw [restrict_eq_smul_map c hs, lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact ((Homeomorph.smulOfNeZero s hs.ne').trans
    (Homeomorph.addLeft c)).measurableEmbedding.lintegral_map f

theorem eLpNorm_eq_rescale {F : Type*} [NormedAddCommGroup F] (c : EuclideanSpace ℝ (Fin 4))
    (hs : 0 < s) (S : Set (EuclideanSpace ℝ (Fin 4))) (f : EuclideanSpace ℝ (Fin 4) → F)
    (p : ℝ≥0∞) : eLpNorm f p (volume.restrict S) = ENNReal.ofReal (s ^ (4 / p.toReal)) *
      eLpNorm (fun y => f (c + s • y)) p (volume.restrict ((fun y => c + s • y) ⁻¹' S)) := by
  rw [restrict_eq_smul_map c hs, eLpNorm_smul_measure_of_ne_zero (by positivity)]
  refine congr_arg₂ (· * ·) ?_ (MeasurableEmbedding.eLpNorm_map_measure (g := f)
    ((Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addLeft c)).measurableEmbedding)
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  simp [div_eq_mul_inv]

theorem rescale_rescale {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    (hs : s ≠ 0) : rescale (-(s⁻¹ • c)) s⁻¹ (rescale c s A) = A := by
  refine funext fun x => ContinuousLinearMap.ext fun w => ?_
  simp [rescale, smul_smul, hs]

/-- The map inverse to `y ↦ c + s • y`. -/
def unscale (c : EuclideanSpace ℝ (Fin 4)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  s⁻¹ • (x - c)

theorem contDiff_unscale : ContDiff ℝ ∞ (unscale c s) := by
  unfold unscale
  fun_prop

theorem unscale_add_smul (hs : s ≠ 0) (y : EuclideanSpace ℝ (Fin 4)) :
    unscale c s (c + s • y) = y := by
  rw [unscale, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem add_smul_unscale (hs : s ≠ 0) (x : EuclideanSpace ℝ (Fin 4)) :
    c + s • unscale c s x = x := by
  rw [unscale, smul_smul, mul_inv_cancel₀ hs, one_smul, add_sub_cancel]

theorem dist_add_smul (hs : 0 ≤ s) (y : EuclideanSpace ℝ (Fin 4)) :
    dist (c + s • y) c = s * ‖y‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs]

theorem IsHoleCutoff.unscale {χ : EuclideanSpace ℝ (Fin 4) → ℝ} (h : IsHoleCutoff 0 r χ)
    (hs : 0 < s) (c : EuclideanSpace ℝ (Fin 4)) :
    IsHoleCutoff c (s * r) (χ ∘ unscale c s) := by
  have h1 (x) : dist x c = s * ‖PropertyP.unscale c s x‖ := by
    rw [← dist_add_smul hs.le, add_smul_unscale hs.ne']
  refine ⟨h.contDiff.comp contDiff_unscale, fun x => h.mem_Icc _, fun x hx => h.eq_zero _ ?_,
    fun x hx => h.eq_one _ ?_⟩
  · rw [h1, mul_div_assoc] at hx
    rw [dist_zero_right]
    exact le_of_mul_le_mul_left hx hs
  · rw [h1] at hx
    rw [dist_zero_right]
    exact le_of_mul_le_mul_left hx hs

theorem eLpNorm_le_of_rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin 4) → F} {k : ℝ} (hs : 0 < s)
    (h : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r, f (c + s • y) = k • g y) (p : ℝ≥0∞) :
    eLpNorm f p (volume.restrict (ball c (s * r))) ≤ ENNReal.ofReal (s ^ (4 / p.toReal)) *
      (‖k‖ₑ * eLpNorm g p (volume.restrict (ball 0 r))) := by
  have hpre : (fun y => c + s • y) ⁻¹' ball c (s * r) = ball 0 r := by
    ext y
    rw [mem_preimage, mem_ball, dist_add_smul hs.le, mem_ball_zero_iff, mul_lt_mul_iff_right₀ hs]
  rw [eLpNorm_eq_rescale c hs, hpre,
    eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_ball h)]
  gcongr
  exact eLpNorm_const_smul_le

section Rescaled

variable {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
  {χ : EuclideanSpace ℝ (Fin 4) → ℝ} {v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}

theorem filledForm_rescale (hs : s ≠ 0) (h0 : χ 0 = 0) (hv : ∀ y ≠ 0, DifferentiableAt ℝ v y) :
    filledForm χ v (rescale c s A) =
      rescale c s (filledForm (χ ∘ unscale c s) (v ∘ unscale c s) A) := by
  funext y
  rw [rescale, filledForm, filledForm, Function.comp_apply, unscale_add_smul hs]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [h0, zero_smul, zero_smul, smul_zero]
  · have h1 : DifferentiableAt ℝ (v ∘ unscale c s) (c + s • y) := by
      refine DifferentiableAt.comp _ ?_ (contDiff_unscale.differentiable (by simp) _)
      rw [unscale_add_smul hs]
      exact hv y hy
    have h2 := gaugeForm_rescale (A := A) h1
    simp only [Function.comp_apply, unscale_add_smul hs] at h2
    rw [h2, rescale, smul_comm]

theorem fillingError_rescale (hs : s ≠ 0) (h0 : χ 0 = 0) (hv : ∀ y ≠ 0, DifferentiableAt ℝ v y)
    {y : EuclideanSpace ℝ (Fin 4)}
    (hB : DifferentiableAt ℝ (filledForm (χ ∘ unscale c s) (v ∘ unscale c s) A) (c + s • y))
    (hA : χ y ≠ 0 → DifferentiableAt ℝ A (c + s • y)) (w w' : EuclideanSpace ℝ (Fin 4)) :
    fillingError χ v (rescale c s A) w w' y =
      s ^ 2 • fillingError (χ ∘ unscale c s) (v ∘ unscale c s) A w w' (c + s • y) := by
  rw [fillingError, fillingError, filledForm_rescale hs h0 hv, formCurvature_rescale hB, smul_sub,
    Function.comp_apply, Function.comp_apply, unscale_add_smul hs]
  congr 1
  by_cases h : χ y = 0
  · rw [h, zero_smul, zero_smul, smul_zero]
  · rw [formCurvature_rescale (hA h), mul_smul_comm, smul_mul_assoc, smul_comm]

end Rescaled

/-- **Filling a puncture.** -/
theorem exists_filling : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {W : Set (EuclideanSpace ℝ (Fin 4))} {c : EuclideanSpace ℝ (Fin 4)} {r Λ E : ℝ},
    0 < r → ball c (8 * r) ⊆ W →
    (∀ x ∈ W, r / 300 < dist x c → ContDiffAt ℝ ∞ A x ∧ ∀ w, (A x w).re = 0) →
    0 ≤ E → E ≤ ε → Λ ^ 2 * r ^ 4 ≤ ε →
    ∫⁻ x in {x | r / 300 < dist x c ∧ dist x c < 8 * r}, ENNReal.ofReal (curvatureSq A x) ≤
      ENNReal.ofReal E →
    (∀ x, r / 300 < dist x c → dist x c < 8 * r →
      selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x) →
    ∃ (χ : EuclideanSpace ℝ (Fin 4) → ℝ) (v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]),
      IsHoleCutoff c r χ ∧ (∀ x ≠ c, ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1) ∧
      (∀ x ∈ W, ContDiffAt ℝ ∞ (filledForm χ v A) x ∧ ∀ w, (filledForm χ v A x w).re = 0) ∧
      ∀ w w', ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ∀ p : ℝ≥0∞, 1 ≤ p → p ≤ 5 / 2 →
        eLpNorm (fillingError χ v A w w') p (volume.restrict (ball c r)) ≤
          ENNReal.ofReal (C * √(E + Λ ^ 2 * r ^ 4) * r ^ (4 / p.toReal - 2)) := by
  obtain ⟨ε, C, χ, hε, hC, hχ, hfill⟩ := exists_filling_of_curvature
  refine ⟨ε / 256, 256 * C, by positivity, by positivity, ?_⟩
  intro A W c r Λ E hr hW hA hE0 hE hΛ hcurv hsd
  set s := 4 * r with hs
  have hs0 : 0 < s := by positivity
  have hy1 {y : EuclideanSpace ℝ (Fin 4)} (h : 1 / 1000 < ‖y‖) : r / 300 < dist (c + s • y) c := by
    rw [dist_add_smul hs0.le]
    have := mul_lt_mul_of_pos_left h hs0
    linarith
  have hy2 {y : EuclideanSpace ℝ (Fin 4)} (h : ‖y‖ < 2) : dist (c + s • y) c < 8 * r := by
    rw [dist_add_smul hs0.le]
    have := mul_lt_mul_of_pos_left h hs0
    linarith
  have hAy {y : EuclideanSpace ℝ (Fin 4)} (h : 1 / 1000 < ‖y‖) (h' : ‖y‖ < 2) :
      DifferentiableAt ℝ A (c + s • y) :=
    (hA _ (hW (mem_ball.2 (hy2 h'))) (hy1 h)).1.differentiableAt (by simp)
  have hre (y : EuclideanSpace ℝ (Fin 4)) (hy : c + s • y ∈ W) (h : 1 / 1000 < ‖y‖)
      (w : EuclideanSpace ℝ (Fin 4)) : (rescale c s A y w).re = 0 := by
    rw [rescale, smul_apply, Quaternion.re_smul, (hA _ hy (hy1 h)).2, smul_zero]
  have hΛs : (Λ * s ^ 2) ^ 2 ≤ ε := by
    rw [hs]
    linarith
  have hcurv' : ∫⁻ y in {y | 1 / 1000 < ‖y‖ ∧ ‖y‖ < 2},
      ENNReal.ofReal (curvatureSq (rescale c s A) y) ≤ ENNReal.ofReal E := by
    refine le_trans ?_ hcurv
    rw [setLIntegral_eq_rescale c hs0 {x | r / 300 < dist x c ∧ dist x c < 8 * r},
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsub : {y | 1 / 1000 < ‖y‖ ∧ ‖y‖ < 2} ⊆
        (fun y => c + s • y) ⁻¹' {x | r / 300 < dist x c ∧ dist x c < 8 * r} :=
      fun y hy => ⟨hy1 hy.1, hy2 hy.2⟩
    refine (setLIntegral_mono' ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)) fun y hy => ?_).trans
      (lintegral_mono_set hsub)
    rw [curvatureSq_rescale (hAy hy.1 hy.2), ENNReal.ofReal_mul (by positivity)]
  have hsd' (y : EuclideanSpace ℝ (Fin 4)) (h : 1 / 1000 < ‖y‖) (h' : ‖y‖ < 2) :
      selfDualSq (rescale c s A) y ≤ (Λ * s ^ 2) ^ 2 + ε * curvatureSq (rescale c s A) y := by
    rw [selfDualSq_rescale (hAy h h'), curvatureSq_rescale (hAy h h')]
    have h2 := mul_le_mul_of_nonneg_left (hsd _ (hy1 h) (hy2 h')) (by positivity : 0 ≤ s ^ 4)
    have h3 : 0 ≤ s ^ 4 * (ε * curvatureSq A (c + s • y)) :=
      mul_nonneg (by positivity) (mul_nonneg hε.le (curvatureSq_nonneg _ _))
    linarith
  obtain ⟨v, hv, hv1, hv2⟩ := hfill (A := rescale c s A) (W := (fun y => c + s • y) ⁻¹' W)
    (fun y hy => hW (mem_ball.2 (hy2 (mem_ball_zero_iff.1 hy))))
    (fun y hy h => ⟨contDiffAt_rescale (hA _ hy (hy1 h)).1, hre y hy h⟩) hE0 (by linarith) hΛs
    hcurv' hsd'
  have h0 : χ 0 = 0 := hχ.eq_zero 0 (by norm_num)
  have hvd (y) (hy : y ≠ 0) : DifferentiableAt ℝ v y := (hv y hy).1.differentiableAt (by simp)
  have hmem {x} (hx : x ∈ W) : unscale c s x ∈ (fun y => c + s • y) ⁻¹' W := by
    rw [mem_preimage, add_smul_unscale hs0.ne']
    exact hx
  have hne {x} (hx : x ≠ c) : unscale c s x ≠ 0 := fun h =>
    hx (by rw [← add_smul_unscale hs0.ne' x, h, smul_zero, add_zero])
  rw [filledForm_rescale hs0.ne' h0 hvd] at hv1
  set B := filledForm (χ ∘ unscale c s) (v ∘ unscale c s) A with hB
  have hBs (x) (hx : x ∈ W) : ContDiffAt ℝ ∞ B x := by
    have h1 := (hv1 _ (hmem hx)).1
    rw [unscale, smul_sub, sub_eq_neg_add] at h1
    have h2 := contDiffAt_rescale h1
    rwa [rescale_rescale hs0.ne'] at h2
  refine ⟨χ ∘ unscale c s, v ∘ unscale c s, ?_, fun x hx => ⟨?_, (hv _ (hne hx)).2⟩,
    fun x hx => ⟨hBs x hx, fun w => ?_⟩, fun w w' hw hw' p h1 hp => ?_⟩
  · have h1 := hχ.unscale hs0 c
    rwa [show s * (1 / 4) = r by rw [hs]; ring] at h1
  · exact (hv _ (hne hx)).1.comp x contDiff_unscale.contDiffAt
  · have h1 := (hv1 _ (hmem hx)).2 w
    rw [rescale, add_smul_unscale hs0.ne', smul_apply, Quaternion.re_smul, smul_eq_mul,
      mul_eq_zero] at h1
    exact h1.resolve_left hs0.ne'
  · have h2 (y) (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4)) :
        fillingError (χ ∘ unscale c s) (v ∘ unscale c s) A w w' (c + s • y) =
          (s ^ 2)⁻¹ • fillingError χ v (rescale c s A) w w' y := by
      have hy' := mem_ball_zero_iff.1 hy
      rw [fillingError_rescale hs0.ne' h0 hvd ((hBs _ (hW (mem_ball.2
        (hy2 (by linarith))))).differentiableAt (by simp)) fun h => hAy ?_ (by linarith), smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul]
      by_contra h'
      exact h (hχ.eq_zero y (by rw [dist_zero_right]; linarith))
    have h3 := eLpNorm_le_of_rescale hs0 h2 p
    rw [show s * (1 / 4) = r by rw [hs]; ring, Real.enorm_of_nonneg (by positivity)] at h3
    refine h3.trans ((mul_le_mul_right (mul_le_mul_right (hv2 w w' hw hw' p h1 hp) _) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp1 : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by finiteness) hp) h1
    set t := 4 / p.toReal with ht
    have ht4 : t ≤ 4 := div_le_self (by norm_num) hp1
    have h4 : s ^ t * (s ^ 2)⁻¹ ≤ 16 * r ^ (t - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0, ← sub_eq_add_neg, hs,
        Real.mul_rpow (by norm_num) hr.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (4 : ℝ) ^ (t - 2) ≤ 4 ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 16 := by norm_num
    have h5 : √(E + (Λ * s ^ 2) ^ 2) ≤ 16 * √(E + Λ ^ 2 * r ^ 4) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow 16, Real.sq_sqrt (by positivity), hs]
      linarith
    have h6 := mul_le_mul h4 (mul_le_mul_of_nonneg_left h5 hC.le) (by positivity) (by positivity)
    linarith

/-- The error of the curvature is continuous. -/
theorem continuousOn_fillingError
    {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    {χ : EuclideanSpace ℝ (Fin 4) → ℝ} {v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} (hr : 0 < r)
    (hχ : IsHoleCutoff c r χ)
    (hA : ∀ x, r / 300 < dist x c → dist x c < r → ContDiffAt ℝ ∞ A x)
    (hv : ∀ x ≠ c, ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1)
    (hB : ∀ x ∈ ball c r, ContDiffAt ℝ ∞ (filledForm χ v A) x) (w w' : EuclideanSpace ℝ (Fin 4)) :
    ContinuousOn (fillingError χ v A w w') (ball c r) := fun x hx => by
  refine (continuousAt_formCurvature (hB x hx) w w').continuousWithinAt.sub
    (ContinuousAt.continuousWithinAt ?_)
  rcases lt_or_ge (dist x c) (r / 2) with h | h
  · refine continuousAt_const (y := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 h)] with y hy
    rw [hχ.eq_zero y (mem_ball.1 hy).le, zero_smul]
  · have hxc : x ≠ c := dist_pos.1 (by linarith)
    have h1 : v x ≠ 0 := norm_pos_iff.1 (by rw [(hv x hxc).2]; exact one_pos)
    exact hχ.contDiff.continuous.continuousAt.smul ((((hv x hxc).1.continuousAt.inv₀ h1).mul
      (continuousAt_formCurvature (hA x (by linarith) hx) w w')).mul (hv x hxc).1.continuousAt)

end FurtherProofs.PropertyP
