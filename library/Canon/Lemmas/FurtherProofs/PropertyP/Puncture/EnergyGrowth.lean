/-
Growth of the curvature on small balls for forms whose self-dual curvature has a small integral.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.GoodGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Energy

/-!
# Growth of the energy

The energy of a connection form with small energy on a ball of radius `R` is at most a multiple of
`s / R` on the concentric ball of radius `s`, up to the integral of the unbounded part of the
self-dual curvature.

## Main results

* `FurtherProofs.PropertyP.exists_integral_curvatureSq_le`
-/

open MeasureTheory Metric Set
open scoped ContDiff Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
  {c : EuclideanSpace ℝ (Fin 4)} {R : ℝ}

/-- The curvature of a form which is smooth up to the boundary of a ball is square integrable. -/
theorem integrableOn_curvatureSq (hR : 0 < R) (hA : ContDiffOn ℝ ∞ A (closedBall c R)) :
    IntegrableOn (curvatureSq A) (ball c R) := by
  have hb : ContDiffOn ℝ ∞ (fun x => Local.components (A x)) (closedBall c R) :=
    Local.components.contDiff.comp_contDiffOn hA
  have h1 := (Local.integrableOn_gradSq hR (hb.of_le (by simp))).const_mul 8
  have h2 : IntegrableOn (fun x => 8 * ‖Local.components (A x)‖ ^ 4) (ball c R) :=
    ((continuousOn_const.mul (hb.continuousOn.norm.pow 4)).integrableOn_compact
      (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have h3 (x) (hx : x ∈ ball c R) : ContDiffAt ℝ ∞ A x :=
    hA.contDiffAt (closedBall_mem_nhds_of_mem hx)
  refine (h1.add h2).mono' (ContinuousOn.aestronglyMeasurable (fun x hx =>
    (continuousAt_curvatureSq (h3 x hx)).continuousWithinAt) measurableSet_ball) ?_
  refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
  rw [Real.norm_of_nonneg (curvatureSq_nonneg A x)]
  exact Local.sum_norm_sq_formCurvature_le ((h3 x hx).differentiableAt (by simp))

/-- The square of the curvature does not depend on the gauge. -/
theorem curvatureSq_gaugeForm {u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} {x : EuclideanSpace ℝ (Fin 4)}
    (hu : ContDiffAt ℝ ∞ u x) (hu1 : ‖u x‖ = 1) (hA : ContDiffAt ℝ ∞ A x) :
    curvatureSq (Local.gaugeForm u A) x = curvatureSq A x := by
  have hu0 : u x ≠ 0 := norm_pos_iff.1 (hu1.symm ▸ one_pos)
  simp only [curvatureSq, Local.formCurvature_gaugeForm (hu.of_le (WithTop.coe_le_coe.2 le_top)) hu0
    (hA.of_le (by simp)), norm_mul, norm_inv, hu1, inv_one, one_mul, mul_one]

/-- **Growth of the energy.**  On a ball of radius `R` let the energy of a connection form be small,
and let the self-dual part of its curvature be bounded, up to a small multiple of the curvature and
an integrable function `f`.  Then the energy on the concentric ball of radius `s` is at most a
multiple of `s / R`, up to a multiple of the integral of `f`. -/
theorem exists_integral_curvatureSq_le : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {f : EuclideanSpace ℝ (Fin 4) → ℝ} {c : EuclideanSpace ℝ (Fin 4)} {R E Λ s : ℝ},
      ContDiffOn ℝ ∞ A (closedBall c R) → (∀ x ∈ closedBall c R, ∀ v, (A x v).re = 0) →
      IntegrableOn f (ball c R) → (∀ x ∈ ball c R, 0 ≤ f x) →
      ∫ x in ball c R, curvatureSq A x ≤ E → E ≤ ε →
      (∀ x ∈ ball c R, selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x + f x) → 0 < s → s ≤ R →
      ∫ x in ball c s, curvatureSq A x ≤
        C * (s / R * (E + Λ ^ 2 * R ^ 4) + ∫ x in ball c R, f x) := by
  obtain ⟨ε, C, hε, hC, hgauge⟩ := Local.exists_coulomb_gauge_growth_add one_pos
  obtain ⟨S, hS, hsob⟩ :=
    Local.exists_integral_pow_four_ball_le FormSpace (one_half_pos (α := ℝ)) one_half_lt_one
  refine ⟨min ε 1, 16 * C + 128 * (S * C) ^ 2 + 16, by positivity, by positivity, ?_⟩
  intro A f c R E Λ s hA hre hf hf0 hE hEε hSD hs hsR
  have hR := hs.trans_le hsR
  set F := ∫ x in ball c R, f x
  have hF : 0 ≤ F := setIntegral_nonneg measurableSet_ball hf0
  have hi := integrableOn_curvatureSq hR hA
  have hsub {t : ℝ} (ht : t ≤ R) : ball c t ⊆ ball c R := ball_subset_ball ht
  have hE0 : 0 ≤ E := (integral_nonneg (curvatureSq_nonneg A)).trans hE
  have hsE : ∫ x in ball c s, curvatureSq A x ≤ E :=
    (setIntegral_mono_set hi (ae_of_all _ (curvatureSq_nonneg A)) (hsub hsR).eventuallyLE).trans hE
  set T := s / R * (E + Λ ^ 2 * R ^ 4) + F
  have hT0 : 0 ≤ T := by positivity
  have hsT : s / R * E ≤ T := by
    have h1 : 0 ≤ s / R * (Λ ^ 2 * R ^ 4) := by positivity
    linarith
  have hCT : 0 ≤ (16 * C + 128 * (S * C) ^ 2) * T := by positivity
  rcases le_or_gt (R / 16) s with hs' | hs'
  · have h1 : E ≤ 16 * (s / R * E) := by
      have h2 : 1 ≤ 16 * (s / R) := by
        rw [← mul_div_assoc, le_div_iff₀ hR]
        linarith
      nlinarith
    linarith
  rcases le_or_gt 1 T with hT1 | hT1
  · have h1 := hEε.trans (min_le_right _ _)
    linarith
  obtain ⟨u, hu, hu1, -, -, hgrow⟩ := hgauge A c R hR hA hre
    (hE.trans (hEε.trans (min_le_left _ _)))
  set a := Local.gaugeForm u A
  have h2s : 2 * s ≤ R := by linarith
  have hA' (x) (hx : x ∈ ball c R) : ContDiffAt ℝ ∞ A x :=
    hA.contDiffAt (closedBall_mem_nhds_of_mem hx)
  have ha (x) (hx : x ∈ ball c R) : ContDiffAt ℝ ∞ a x :=
    Local.contDiffAt_gaugeForm (n := ∞) hu.contDiffAt (norm_pos_iff.1 ((hu1 x).symm ▸ one_pos))
      (hA' x hx)
  have hb : ContDiffOn ℝ ∞ (fun x => Local.components (a x)) (ball c R) :=
    Local.components.contDiff.comp_contDiffOn fun x hx => (ha x hx).contDiffWithinAt
  have hSD' (x) (hx : x ∈ ball c R) : selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x + f x :=
    (hSD x hx).trans (by
      gcongr
      exacts [curvatureSq_nonneg A x, min_le_left _ _])
  obtain ⟨h2, h3⟩ := hgrow f c Λ (2 * s) (hsub (one_mul R).le) (by rwa [one_mul])
    (by rwa [one_mul]) (by rwa [one_mul]) (by positivity) (by linarith)
  rw [one_mul] at h2 h3
  set B := (∫ x in ball c R, curvatureSq A x) + Λ ^ 2 * R ^ 4 + R / (2 * s) * F with hB
  have hBT : 2 * s / R * B ≤ 2 * T := by
    have h1 : 2 * s / R * B =
        2 * (s / R * ((∫ x in ball c R, curvatureSq A x) + Λ ^ 2 * R ^ 4)) + F := by
      rw [hB]
      field_simp
    have h4 : s / R * ((∫ x in ball c R, curvatureSq A x) + Λ ^ 2 * R ^ 4) ≤
        s / R * (E + Λ ^ 2 * R ^ 4) := by gcongr
    linarith
  have h2' : ∫ x in ball c (2 * s), ‖Local.components (a x)‖ ^ 2 ≤ C * (2 * s) ^ 2 * (2 * T) :=
    calc _ ≤ C * (2 * s) ^ 3 / R * B := h2
      _ = C * (2 * s) ^ 2 * (2 * s / R * B) := by ring
      _ ≤ _ := by gcongr
  have h3' : ∫ x in ball c (2 * s), Local.gradSq (fun y => Local.components (a y)) x ≤
      C * (2 * T) :=
    calc _ ≤ C * (2 * s) / R * B := h3
      _ = C * (2 * s / R * B) := by ring
      _ ≤ _ := by gcongr
  have hcl : closedBall c (2 * s) ⊆ ball c R := closedBall_subset_ball (by linarith)
  have i2 : IntegrableOn (fun x => ‖Local.components (a x)‖ ^ 2) (ball c (2 * s)) :=
    (((hb.continuousOn.mono hcl).norm.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have i3 := Local.integrableOn_gradSq (by positivity) ((hb.mono hcl).of_le (by simp))
  have h4 := hsob (fun x => Local.components (a x)) c (2 * s) (by positivity)
    (hb.mono (hsub h2s)) i2 i3
  rw [one_div, inv_mul_cancel_left₀ two_ne_zero, integral_add (i2.const_mul _) i3,
    integral_const_mul] at h4
  have h4' : ∫ x in ball c s, ‖Local.components (a x)‖ ^ 4 ≤ 16 * (S * C) ^ 2 * T :=
    calc _ ≤ (S * (((2 * s) ^ 2)⁻¹ * (C * (2 * s) ^ 2 * (2 * T)) + C * (2 * T))) ^ 2 := by
          have h5 : 0 ≤ ∫ x in ball c (2 * s), Local.gradSq (fun y => Local.components (a y)) x :=
            integral_nonneg (Local.gradSq_nonneg _)
          refine h4.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
          gcongr
      _ = 16 * (S * C) ^ 2 * T ^ 2 := by
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          exact pow_le_of_le_one hT0 hT1.le two_ne_zero
  have hs2 : ball c s ⊆ ball c (2 * s) := ball_subset_ball (by linarith)
  have i4 : IntegrableOn (fun x => ‖Local.components (a x)‖ ^ 4) (ball c s) :=
    (((hb.continuousOn.mono hcl).norm.pow 4).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set (hs2.trans ball_subset_closedBall)
  calc ∫ x in ball c s, curvatureSq A x
      ≤ ∫ x in ball c s, (8 * Local.gradSq (fun y => Local.components (a y)) x +
          8 * ‖Local.components (a x)‖ ^ 4) := by
        refine setIntegral_mono_on (hi.mono_set (hsub hsR))
          (((i3.mono_set hs2).const_mul 8).add (i4.const_mul 8)) measurableSet_ball fun x hx => ?_
        rw [← curvatureSq_gaugeForm hu.contDiffAt (hu1 x) (hA' x (hsub hsR hx))]
        exact Local.sum_norm_sq_formCurvature_le ((ha x (hsub hsR hx)).differentiableAt (by simp))
    _ ≤ 8 * (C * (2 * T)) + 8 * (16 * (S * C) ^ 2 * T) := by
        rw [integral_add ((i3.mono_set hs2).const_mul 8) (i4.const_mul 8), integral_const_mul,
          integral_const_mul]
        gcongr
        exact (setIntegral_mono_set i3 (ae_of_all _ (Local.gradSq_nonneg _))
          hs2.eventuallyLE).trans h3'
    _ ≤ _ := by linarith

end FurtherProofs.PropertyP
