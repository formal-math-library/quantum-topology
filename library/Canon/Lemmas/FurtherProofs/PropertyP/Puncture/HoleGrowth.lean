/-
Growth of the curvature on shells about a hole in which a form has small curvature.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.EnergyGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Filling

/-!
# Growth of the energy about a hole

A connection form is given on a ball off a much smaller ball about its centre.  If its energy is
small, then the energy up to the radius `s` is at most a multiple of `s`, up to the energy near the
hole: the form is extended over the hole by one with small energy there.

## Main results

* `FurtherProofs.PropertyP.lintegral_curvatureSq_filledForm_le`: the energy of the extension.
* `FurtherProofs.PropertyP.exists_lintegral_curvatureSq_hole_le`: the growth.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal Quaternion Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
  {χ : EuclideanSpace ℝ (Fin 4) → ℝ} {v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
  {c : EuclideanSpace ℝ (Fin 4)} {r : ℝ}

/-- The square of a sum of two quaternions. -/
private theorem enorm_add_sq_le {a b d : ℍ[ℝ]} (h : ‖b‖ ≤ ‖d‖) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖d‖ₑ ^ 2 := by
  have h1 : ‖a + b‖₊ ^ 2 ≤ 2 * ‖a‖₊ ^ 2 + 2 * ‖d‖₊ ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
      sq_nonneg (‖a‖ - ‖d‖)]
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h1

/-- The energy is the sum of the integrals of the components. -/
theorem lintegral_ofReal_curvatureSq {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : IsOpen S)
    (hA : ∀ x ∈ S, ContDiffAt ℝ ∞ A x) :
    ∫⁻ x in S, ENNReal.ofReal (curvatureSq A x) = ∑ i, ∑ j, ∫⁻ x in S,
      ‖Local.formCurvature A x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ₑ ^ 2 := by
  have h1 (i j : Fin 4) : AEMeasurable (fun x => ‖Local.formCurvature A x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ₑ ^ 2) (volume.restrict S) :=
    (ContinuousOn.aemeasurable (fun x hx => (continuousAt_formCurvature (hA x hx) _ _).enorm
      |>.continuousWithinAt) hS.measurableSet).pow_const 2
  simp only [← lintegral_finsetSum' _ fun j _ => h1 _ j,
    ← lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => h1 i j]
  refine lintegral_congr fun x => ?_
  rw [curvatureSq, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The energy of a form which fills a hole.** -/
theorem lintegral_curvatureSq_filledForm_le {K : ℝ} (hr : 0 < r) (hχ : IsHoleCutoff c r χ)
    (hv : ∀ x ≠ c, ‖v x‖ = 1)
    (hA : ∀ x, r / 300 < dist x c → dist x c < r → ContDiffAt ℝ ∞ A x)
    (hB : ∀ x ∈ ball c r, ContDiffAt ℝ ∞ (filledForm χ v A) x)
    (h : ∀ w w', ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 →
      eLpNorm (fillingError χ v A w w') 2 (volume.restrict (ball c r)) ≤ ENNReal.ofReal K) :
    ∫⁻ x in ball c r, ENNReal.ofReal (curvatureSq (filledForm χ v A) x) ≤
      32 * ENNReal.ofReal K ^ 2 +
        2 * ∫⁻ x in {x | r / 300 < dist x c ∧ dist x c < r}, ENNReal.ofReal (curvatureSq A x) := by
  set S := {x | r / 300 < dist x c ∧ dist x c < r} with hS
  have hSo : IsOpen S := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hSb : S ⊆ ball c r := fun x hx => hx.2
  rw [lintegral_ofReal_curvatureSq isOpen_ball hB,
    lintegral_ofReal_curvatureSq hSo fun x hx => hA x hx.1 hx.2]
  have h1 (i j : Fin 4) : ∫⁻ x in ball c r, ‖Local.formCurvature (filledForm χ v A) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ₑ ^ 2 ≤ 2 * ENNReal.ofReal K ^ 2 +
        2 * ∫⁻ x in S, ‖Local.formCurvature A x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖ₑ ^ 2 := by
    set w : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i 1
    set w' : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single j 1
    have hm : AEMeasurable (S.indicator fun x => 2 * ‖Local.formCurvature A x w w'‖ₑ ^ 2)
        (volume.restrict (ball c r)) := by
      refine AEMeasurable.restrict ((aemeasurable_indicator_iff hSo.measurableSet).2 ?_)
      exact ((ContinuousOn.aemeasurable (fun x hx => (continuousAt_formCurvature
        (hA x hx.1 hx.2) w w').enorm.continuousWithinAt) hSo.measurableSet).pow_const 2).const_mul 2
    have h2 : ∫⁻ x in ball c r, 2 * ‖fillingError χ v A w w' x‖ₑ ^ 2 ≤
        2 * ENNReal.ofReal K ^ 2 := by
      rw [lintegral_const_mul' _ _ (by norm_num)]
      have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := fillingError χ v A w w')
        (μ := volume.restrict (ball c r)) (p := 2) two_ne_zero
      norm_num at h3
      rw [← h3]
      gcongr
      exact h w w' (by simp [w]) (by simp [w'])
    calc _ ≤ ∫⁻ x in ball c r, (2 * ‖fillingError χ v A w w' x‖ₑ ^ 2 +
          S.indicator (fun x => 2 * ‖Local.formCurvature A x w w'‖ₑ ^ 2) x) := by
          refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
          have h3 : Local.formCurvature (filledForm χ v A) x w w' = fillingError χ v A w w' x +
              χ x • ((v x)⁻¹ * Local.formCurvature A x w w' * v x) := by
            rw [fillingError, sub_add_cancel]
          by_cases hxS : x ∈ S
          · have hxc : x ≠ c := by
              rintro rfl
              have := hxS.1
              rw [dist_self] at this
              linarith
            have h4 : ‖χ x • ((v x)⁻¹ * Local.formCurvature A x w w' * v x)‖ ≤
                ‖Local.formCurvature A x w w'‖ := by
              rw [norm_smul, norm_mul, norm_mul, norm_inv, hv x hxc, inv_one, one_mul, mul_one,
                Real.norm_of_nonneg (hχ.mem_Icc x).1]
              exact mul_le_of_le_one_left (norm_nonneg _) (hχ.mem_Icc x).2
            rw [indicator_of_mem hxS, h3]
            exact enorm_add_sq_le h4
          · have h4 : χ x = 0 := hχ.eq_zero x (by
              by_contra h5
              exact hxS ⟨by linarith, hx⟩)
            rw [h3, h4, zero_smul, add_zero, indicator_of_notMem hxS, add_zero, two_mul]
            exact le_self_add
      _ ≤ _ := by
          rw [lintegral_add_right' _ hm, setLIntegral_indicator hSo.measurableSet,
            inter_eq_self_of_subset_left hSb]
          exact add_le_add h2 (lintegral_const_mul' _ _ (by norm_num)).le
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Off the hole the curvature of the extended form is that of the form. -/
theorem formCurvature_filledForm {x : EuclideanSpace ℝ (Fin 4)} (hχ : IsHoleCutoff c r χ)
    (hx : r ≤ dist x c) (hv : ContDiffAt ℝ ∞ v x) (hv1 : ‖v x‖ = 1) (hA : ContDiffAt ℝ ∞ A x)
    (w w' : EuclideanSpace ℝ (Fin 4)) : Local.formCurvature (filledForm χ v A) x w w' =
      (v x)⁻¹ * Local.formCurvature A x w w' * v x := by
  have hv0 : v x ≠ 0 := norm_pos_iff.1 (hv1.symm ▸ one_pos)
  have h1 : χ x = 1 := hχ.eq_one x hx
  have h2 : fderiv ℝ χ x = 0 := IsLocalMax.fderiv_eq_zero <| Filter.Eventually.of_forall fun y =>
    (hχ.mem_Icc y).2.trans_eq h1.symm
  have h3 : DifferentiableAt ℝ (Local.gaugeForm v A) x :=
    (Local.contDiffAt_gaugeForm (n := ∞) hv hv0 hA).differentiableAt (by simp)
  have h4 := formCurvature_smul (hχ.contDiff.differentiable (by simp) x) h3 w w'
  rw [h1, h2, one_smul, zero_apply, zero_apply, zero_smul, zero_smul, sub_zero, add_zero, one_pow,
    sub_self, zero_smul, add_zero] at h4
  exact h4.trans (Local.formCurvature_gaugeForm (hv.of_le (WithTop.coe_le_coe.2 le_top)) hv0
    (hA.of_le (by simp)) w w')

/-- The self-dual part of the curvature is bounded by the curvature. -/
theorem selfDualSq_le_curvatureSq (x : EuclideanSpace ℝ (Fin 4)) :
    selfDualSq A x ≤ 2 * curvatureSq A x := by
  set F : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j => Local.formCurvature A x (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  have h1 : selfDualSq A x = ‖F 0 1 + F 2 3‖ ^ 2 + ‖F 0 2 + F 3 1‖ ^ 2 + ‖F 0 3 + F 1 2‖ ^ 2 :=
    Fin.sum_univ_three _
  have h2 : curvatureSq A x = ∑ i, ∑ j, ‖F i j‖ ^ 2 := rfl
  have h3 (a b : ℍ[ℝ]) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
      sq_nonneg (‖a‖ - ‖b‖)]
  have h4 := fun i j => sq_nonneg ‖F i j‖
  rw [h1, h2]
  simp only [Fin.sum_univ_four]
  linarith [h3 (F 0 1) (F 2 3), h3 (F 0 2) (F 3 1), h3 (F 0 3) (F 1 2), h4 0 0, h4 1 0, h4 1 1,
    h4 1 3, h4 2 0, h4 2 1, h4 2 2, h4 3 0, h4 3 2, h4 3 3]

/-- **Growth of the energy about a hole.** -/
theorem exists_lintegral_curvatureSq_hole_le : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {c : EuclideanSpace ℝ (Fin 4)} {r R s E E' Λ : ℝ}, 0 < r → 8 * r ≤ s → s ≤ R →
      (∀ x ∈ closedBall c R, r / 300 < dist x c → ContDiffAt ℝ ∞ A x ∧ ∀ w, (A x w).re = 0) →
      0 ≤ E → E ≤ ε → 0 ≤ E' → E' ≤ ε → Λ ^ 2 * R ^ 4 ≤ ε →
      ∫⁻ x in {x | r / 300 < dist x c ∧ dist x c < R}, ENNReal.ofReal (curvatureSq A x) ≤
        ENNReal.ofReal E →
      ∫⁻ x in {x | r / 300 < dist x c ∧ dist x c < 8 * r}, ENNReal.ofReal (curvatureSq A x) ≤
        ENNReal.ofReal E' →
      (∀ x, r / 300 < dist x c → dist x c < R → selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x) →
      ∫⁻ x in {x | r < dist x c ∧ dist x c < s}, ENNReal.ofReal (curvatureSq A x) ≤
        ENNReal.ofReal (C * (s / R * (E + Λ ^ 2 * R ^ 4) + E' + Λ ^ 2 * r ^ 4)) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, hgrow⟩ := exists_integral_curvatureSq_le
  obtain ⟨ε₂, C₂, hε₂, hC₂, hfill⟩ := exists_filling
  set D := 32 * C₂ ^ 2 + 2 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min ε₂ (ε₁ / (2 * D + 1)), C₁ * (3 * D + 1), by positivity, by positivity, ?_⟩
  set ε := min ε₂ (ε₁ / (2 * D + 1)) with hε
  have hεε₂ : ε ≤ ε₂ := min_le_left _ _
  have hεε₁ : (2 * D + 1) * ε ≤ ε₁ := by
    have h1 : ε ≤ ε₁ / (2 * D + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ ε₁ := by nlinarith
  intro A c r R s E E' Λ hr hrs hsR hA hE0 hE hE'0 hE' hΛ hEA hEA' hsd
  have hs : 0 < s := by linarith
  have hR : 0 < R := hs.trans_le hsR
  have hrR : r < R := by linarith
  have hΛr : Λ ^ 2 * r ^ 4 ≤ Λ ^ 2 * R ^ 4 := by gcongr
  have hr0 : 0 ≤ Λ ^ 2 * r ^ 4 := by positivity
  -- the extension over the hole
  obtain ⟨χ, v, hχ, hv, hB, herr⟩ := hfill (W := closedBall c R) (r := r) (Λ := Λ) (E := E') hr
    ((ball_subset_ball (by linarith)).trans ball_subset_closedBall) hA hE'0 (hE'.trans hεε₂)
    ((hΛr.trans hΛ).trans hεε₂) hEA' fun x h1 h2 => (hsd x h1 (by linarith)).trans (by
      gcongr
      exact curvatureSq_nonneg _ _)
  set B := filledForm χ v A
  have hoff (x) (hx : x ∈ closedBall c R) (hxr : r ≤ dist x c) (w w') :
      Local.formCurvature B x w w' = (v x)⁻¹ * Local.formCurvature A x w w' * v x := by
    have hxc : x ≠ c := dist_pos.1 (hr.trans_le hxr)
    exact formCurvature_filledForm hχ hxr (hv x hxc).1 (hv x hxc).2
      (hA x hx (by linarith)).1 w w'
  have hconj (x) (hxr : r ≤ dist x c) (F : ℍ[ℝ]) : ‖(v x)⁻¹ * F * v x‖ = ‖F‖ := by
    rw [norm_mul, norm_mul, norm_inv, (hv x (dist_pos.1 (hr.trans_le hxr))).2, inv_one, one_mul,
      mul_one]
  have hBA (x) (hx : x ∈ closedBall c R) (hxr : r ≤ dist x c) :
      curvatureSq B x = curvatureSq A x ∧ selfDualSq B x = selfDualSq A x := by
    simp only [curvatureSq, selfDualSq, selfDual, hoff x hx hxr, ← mul_add, ← add_mul, hconj x hxr,
      and_self]
  -- the energy in the hole
  set F := D * (E' + Λ ^ 2 * r ^ 4) with hF
  have hF0 : 0 ≤ F := by positivity
  have hhole : ∫⁻ x in ball c r, ENNReal.ofReal (curvatureSq B x) ≤ ENNReal.ofReal F := by
    have h1 := lintegral_curvatureSq_filledForm_le (K := C₂ * √(E' + Λ ^ 2 * r ^ 4)) hr hχ
      (fun x hx => (hv x hx).2) (fun x h1 h2 => (hA x (h2.le.trans hrR.le) h1).1)
      (fun x hx => (hB x (hx.le.trans hrR.le)).1) fun w w' hw hw' => by
        have h2 : (2 : ℝ≥0∞) ≤ 5 / 2 := by
          rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
          norm_num
        have h3 : (4 : ℝ) / 2 - 2 = 0 := by norm_num
        simpa [h3] using herr w w' hw hw' 2 one_le_two h2
    have h2 : {x | r / 300 < dist x c ∧ dist x c < r} ⊆
        {x | r / 300 < dist x c ∧ dist x c < 8 * r} := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    calc _ ≤ 32 * ENNReal.ofReal (C₂ * √(E' + Λ ^ 2 * r ^ 4)) ^ 2 + 2 * ENNReal.ofReal E' := by
          refine h1.trans ?_
          gcongr
          exact (lintegral_mono_set h2).trans hEA'
      _ = ENNReal.ofReal (32 * (C₂ * √(E' + Λ ^ 2 * r ^ 4)) ^ 2 + 2 * E') := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := 32) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal F := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow, Real.sq_sqrt (by positivity), hF, hD]
          linarith
  have hi := integrableOn_curvatureSq hR fun x hx => (hB x hx).1.contDiffWithinAt
  have hofReal {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : S ⊆ ball c R) :
      ENNReal.ofReal (∫ x in S, curvatureSq B x) = ∫⁻ x in S, ENNReal.ofReal (curvatureSq B x) :=
    ofReal_integral_eq_lintegral_ofReal (hi.mono_set hS) (ae_of_all _ (curvatureSq_nonneg B))
  have hrB : ball c r ⊆ ball c R := ball_subset_ball hrR.le
  have hhole' : ∫ x in ball c r, curvatureSq B x ≤ F := by
    rwa [← ENNReal.ofReal_le_ofReal_iff hF0, hofReal hrB]
  have htotal : ∫ x in ball c R, curvatureSq B x ≤ F + E := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hofReal subset_rfl,
      ENNReal.ofReal_add hF0 hE0]
    have h1 : ball c R ⊆ ball c r ∪ {x | r ≤ dist x c ∧ dist x c < R} := fun x hx =>
      (lt_or_ge (dist x c) r).imp id fun h => ⟨h, hx⟩
    have h2 : MeasurableSet {x | r ≤ dist x c ∧ dist x c < R} :=
      (measurableSet_le measurable_const (measurable_id.dist measurable_const)).inter
        (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)
    refine (lintegral_mono_set h1).trans ((lintegral_union_le _ _ _).trans
      (add_le_add hhole (le_trans ?_ hEA)))
    refine (setLIntegral_congr_fun h2 fun x hx => ?_).trans_le (lintegral_mono_set fun x hx =>
      ⟨by linarith [hx.1], hx.2⟩)
    rw [(hBA x hx.2.le hx.1).1]
  -- the growth
  have hmain := hgrow (A := B) (f := (ball c r).indicator fun x => 2 * curvatureSq B x)
    (c := c) (R := R) (E := F + E) (Λ := Λ) (s := s) (fun x hx => (hB x hx).1.contDiffWithinAt)
    (fun x hx => (hB x hx).2) ((hi.const_mul 2).indicator measurableSet_ball)
    (fun x hx => indicator_nonneg (fun x _ => by have := curvatureSq_nonneg B x; positivity) x)
    htotal ?_ ?_ hs hsR
  rotate_left
  · have h1 : E' + Λ ^ 2 * r ^ 4 ≤ 2 * ε := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hD0.le
    linarith
  · intro x hx
    have h1 : 0 ≤ ε₁ * curvatureSq B x := mul_nonneg hε₁.le (curvatureSq_nonneg B x)
    rcases lt_or_ge (dist x c) r with h | h
    · rw [indicator_of_mem (mem_ball.2 h)]
      linarith [selfDualSq_le_curvatureSq (A := B) x, sq_nonneg Λ]
    · have h2 : x ∉ ball c r := fun h' => h.not_gt h'
      obtain ⟨h3, h4⟩ := hBA x (ball_subset_closedBall hx) h
      rw [indicator_of_notMem h2, add_zero, h3, h4]
      refine (hsd x (by linarith) hx).trans ?_
      gcongr
      exact curvatureSq_nonneg _ _
  rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right hrB,
    integral_const_mul] at hmain
  have hsB : ball c s ⊆ ball c R := ball_subset_ball hsR
  have hm : MeasurableSet {x | r < dist x c ∧ dist x c < s} :=
    (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
      (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)
  calc ∫⁻ x in {x | r < dist x c ∧ dist x c < s}, ENNReal.ofReal (curvatureSq A x)
      = ∫⁻ x in {x | r < dist x c ∧ dist x c < s}, ENNReal.ofReal (curvatureSq B x) :=
        setLIntegral_congr_fun hm fun x hx => by
          rw [(hBA x (hx.2.le.trans hsR) hx.1.le).1]
    _ ≤ ∫⁻ x in ball c s, ENNReal.ofReal (curvatureSq B x) :=
        lintegral_mono_set fun x hx => hx.2
    _ = ENNReal.ofReal (∫ x in ball c s, curvatureSq B x) := (hofReal hsB).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (hmain.trans ?_)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC₁.le
        have h1 : s / R ≤ 1 := (div_le_one hR).2 hsR
        have h2 : s / R * F ≤ F := mul_le_of_le_one_left hF0 h1
        have h3 : 0 ≤ s / R * (E + Λ ^ 2 * R ^ 4) := by positivity
        have h4 := mul_nonneg hD0.le h3
        rw [hF] at h2 hhole'
        linarith

end FurtherProofs.PropertyP
