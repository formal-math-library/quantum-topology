/-
Coulomb gauges with growth conditions for connection forms with bounded self-dual curvature.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Coulomb
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth

/-!
# Good gauges on balls

A connection form on a ball with small curvature, whose self-dual curvature is bounded up to a small
multiple of the curvature, has a gauge in which the form and its derivatives satisfy growth
conditions on small balls.

## Main results

* `FurtherProofs.PropertyP.Local.exists_coulomb_gauge_growth`
-/

open MeasureTheory Metric Set
open scoped ContDiff Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP.Local

/-- The derivative of a function which is smooth on a closed ball is square integrable. -/
theorem integrableOn_gradSq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : EuclideanSpace ℝ (Fin 4) → F} {c : EuclideanSpace ℝ (Fin 4)} {R : ℝ} (hR : 0 < R)
    (hb : ContDiffOn ℝ 1 b (closedBall c R)) : IntegrableOn (gradSq b) (ball c R) := by
  have hu : UniqueDiffOn ℝ (closedBall c R) :=
    uniqueDiffOn_convex (convex_closedBall c R)
      ⟨c, ball_subset_interior_closedBall (mem_ball_self hR)⟩
  have h := hb.continuousOn_fderivWithin hu le_rfl
  have h1 : IntegrableOn (fun x => ∑ i, ‖fderivWithin ℝ b (closedBall c R) x
      (EuclideanSpace.single i 1)‖ ^ 2) (closedBall c R) :=
    (continuousOn_finsetSum _ fun i _ =>
      ((h.clm_apply continuousOn_const).norm.pow 2)).integrableOn_compact (isCompact_closedBall c R)
  refine (h1.mono_set ball_subset_closedBall).congr_fun (fun x hx => ?_) measurableSet_ball
  simp only [gradSq, pd, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hx)]

/-- A form that is smooth up to the boundary, without divergence and with small derivatives. -/
theorem isCoulombForm_of_contDiffOn
    {a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    {c : EuclideanSpace ℝ (Fin 4)} {R κ : ℝ} (hR : 0 < R) (ha : ContDiffOn ℝ ∞ a (closedBall c R))
    (hdiv : ∀ x ∈ ball c R,
      ∑ i, fderiv ℝ a x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0)
    (hκ : ∫ x in ball c R, ((R ^ 2)⁻¹ * ‖components (a x)‖ ^ 2 +
      gradSq (fun y => components (a y)) x) ≤ κ) : IsCoulombForm a c R κ := by
  have hb : ContDiffOn ℝ ∞ (fun x => components (a x)) (closedBall c R) :=
    components.contDiff.comp_contDiffOn ha
  exact ⟨ha.mono ball_subset_closedBall, ((hb.continuousOn.norm.pow 2).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,
    integrableOn_gradSq hR (hb.of_le (by simp)), hdiv, hκ⟩

/-- **Good gauges.**  A connection form with small curvature on a ball has a gauge without
divergence and with derivatives bounded by the curvature; near points `x₀` where the self-dual
curvature is bounded, up to a small multiple of the curvature and an integrable function `f`, the
form and its derivatives satisfy growth conditions. -/
theorem exists_coulomb_gauge_growth_add {θ : ℝ} (hθ : 0 < θ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
      (c : EuclideanSpace ℝ (Fin 4)) (R : ℝ), 0 < R → ContDiffOn ℝ ∞ A (closedBall c R) →
      (∀ x ∈ closedBall c R, ∀ v, (A x v).re = 0) →
      ∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ^ 2 ≤ ε →
      ∃ u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
        (∀ x ∈ ball c R, ∑ i, fderiv ℝ (gaugeForm u A) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) ∧
        ∫ x in ball c R, ((R ^ 2)⁻¹ * ‖components (gaugeForm u A x)‖ ^ 2 +
            gradSq (fun y => components (gaugeForm u A y)) x) ≤
          C * ∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ^ 2 ∧
        ∀ (f : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (Λ s : ℝ),
          ball x₀ (θ * R) ⊆ ball c R → IntegrableOn f (ball x₀ (θ * R)) →
          (∀ x ∈ ball x₀ (θ * R), 0 ≤ f x) →
          (∀ x ∈ ball x₀ (θ * R), ∑ i, ‖selfDual (fun j l => formCurvature A x
            (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) i‖ ^ 2 ≤ Λ ^ 2 +
              ε * ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖ ^ 2 + f x) →
          0 < s → s ≤ θ * R / 8 →
          ∫ x in ball x₀ s, ‖components (gaugeForm u A x)‖ ^ 2 ≤ C * s ^ 3 / R *
              ((∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖ ^ 2) + Λ ^ 2 * R ^ 4 +
                R / s * ∫ x in ball x₀ (θ * R), f x) ∧
            ∫ x in ball x₀ s, gradSq (fun y => components (gaugeForm u A y)) x ≤ C * s / R *
              ((∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖ ^ 2) + Λ ^ 2 * R ^ 4 +
                R / s * ∫ x in ball x₀ (θ * R), f x) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h₁⟩ := exists_coulomb_gauge
  obtain ⟨ε₂, C₂, hε₂, hC₂, h₂⟩ := exists_growth hθ
  refine ⟨min (min ε₁ ε₂) (ε₂ / C₁), C₁ + C₂ * (C₁ + 1), by positivity, by positivity, ?_⟩
  intro A c R hR hA hre hE
  obtain ⟨u, hu, hu1, hdiv, hbd⟩ := h₁ A c R hR hA hre (hE.trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  set E := ∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)‖ ^ 2
  have hE0 : 0 ≤ E := integral_nonneg fun x => by positivity
  have hu0 : ∀ x, u x ≠ 0 := fun x => norm_pos_iff.1 ((hu1 x).symm ▸ one_pos)
  have ha : ContDiffOn ℝ ∞ (gaugeForm u A) (closedBall c R) := fun x hx =>
    contDiffWithinAt_gaugeForm hu.contDiffAt (hu0 x) (hA x hx)
  have hN : ∫ x in ball c R, ((R ^ 2)⁻¹ * ‖components (gaugeForm u A x)‖ ^ 2 +
      gradSq (fun y => components (gaugeForm u A y)) x) ≤ C₁ * E := by
    refine le_trans (le_of_eq ?_) hbd
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    simp only [norm_sq_components]
    rw [gradSq_components ((ha.contDiffAt (closedBall_mem_nhds_of_mem hx)).differentiableAt
      (by simp))]
  have hF : ∀ x ∈ ball c R, ∀ v w,
      formCurvature (gaugeForm u A) x v w = (u x)⁻¹ * formCurvature A x v w * u x :=
    fun x hx => formCurvature_gaugeForm (hu.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (hu0 x)
      ((hA.contDiffAt (closedBall_mem_nhds_of_mem hx)).of_le (by simp))
  have hconj : ∀ x X, ‖(u x)⁻¹ * X * u x‖ = ‖X‖ := fun x X => by
    rw [norm_mul, norm_mul, norm_inv, hu1, inv_one, one_mul, mul_one]
  refine ⟨u, hu, hu1, hdiv, hN.trans (by gcongr; nlinarith), ?_⟩
  intro f x₀ Λ s hsub hf hf0 hSD hs hsR
  have key := h₂ (gaugeForm u A) f c x₀ R (C₁ * E) Λ s hR
    (isCoulombForm_of_contDiffOn hR ha hdiv hN) ?_ hsub hf hf0 (fun x hx => ?_) hs hsR
  · set Z := R / s * ∫ x in ball x₀ (θ * R), f x
    have hZ : 0 ≤ Z := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball hf0)
    set B := E + Λ ^ 2 * R ^ 4 + Z
    have h1 : C₁ * E + Λ ^ 2 * R ^ 4 + Z ≤ (C₁ + 1) * B := by
      have h2 : 0 ≤ C₁ * (Λ ^ 2 * R ^ 4 + Z) := by positivity
      simp only [B]
      linarith
    have h2 : 0 ≤ B := by positivity
    refine ⟨key.1.trans ?_, key.2.trans ?_⟩
    · calc _ ≤ C₂ * s ^ 3 / R * ((C₁ + 1) * B) := by
            gcongr
        _ = (C₂ * (C₁ + 1)) * s ^ 3 / R * B := by ring
        _ ≤ _ := by
            gcongr
            linarith
    · calc _ ≤ C₂ * s / R * ((C₁ + 1) * B) := by
            gcongr
        _ = (C₂ * (C₁ + 1)) * s / R * B := by ring
        _ ≤ _ := by
            gcongr
            linarith
  · have h1 := hE.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC₁, mul_comm] at h1
  · have h1 : ∀ i, selfDual (fun j l => formCurvature (gaugeForm u A) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) i = (u x)⁻¹ * selfDual (fun j l =>
          formCurvature A x (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) i * u x :=
      fun i => by
        simp only [selfDual, hF x (hsub hx), mul_add, add_mul]
    simp only [h1, hconj]
    simp only [hF x (hsub hx), hconj]
    refine (hSD x hx).trans ?_
    gcongr
    exact (min_le_left _ _).trans (min_le_right _ _)

/-- **Good gauges.**  A connection form with small curvature on a ball has a gauge without
divergence and with derivatives bounded by the curvature; near points `x₀` where the self-dual
curvature is bounded, up to a small multiple of the curvature, the form and its derivatives satisfy
growth conditions. -/
theorem exists_coulomb_gauge_growth {θ : ℝ} (hθ : 0 < θ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
      (c : EuclideanSpace ℝ (Fin 4)) (R : ℝ), 0 < R → ContDiffOn ℝ ∞ A (closedBall c R) →
      (∀ x ∈ closedBall c R, ∀ v, (A x v).re = 0) →
      ∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ^ 2 ≤ ε →
      ∃ u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
        (∀ x ∈ ball c R, ∑ i, fderiv ℝ (gaugeForm u A) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) ∧
        ∫ x in ball c R, ((R ^ 2)⁻¹ * ‖components (gaugeForm u A x)‖ ^ 2 +
            gradSq (fun y => components (gaugeForm u A y)) x) ≤
          C * ∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ^ 2 ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin 4)) (Λ s : ℝ), ball x₀ (θ * R) ⊆ ball c R →
          (∀ x ∈ ball x₀ (θ * R), ∑ i, ‖selfDual (fun j l => formCurvature A x
            (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) i‖ ^ 2 ≤ Λ ^ 2 +
              ε * ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖ ^ 2) →
          0 < s → s ≤ θ * R / 8 →
          ∫ x in ball x₀ s, ‖components (gaugeForm u A x)‖ ^ 2 ≤ C * s ^ 3 / R *
              ((∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖ ^ 2) + Λ ^ 2 * R ^ 4) ∧
            ∫ x in ball x₀ s, gradSq (fun y => components (gaugeForm u A y)) x ≤ C * s / R *
              ((∫ x in ball c R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖ ^ 2) + Λ ^ 2 * R ^ 4) := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_coulomb_gauge_growth_add hθ
  refine ⟨ε, C, hε, hC, fun A c R hR hA hre hE => ?_⟩
  obtain ⟨u, hu, hu1, hdiv, hbd, hg⟩ := h A c R hR hA hre hE
  refine ⟨u, hu, hu1, hdiv, hbd, fun x₀ Λ s hsub hSD hs hsR => ?_⟩
  simpa using hg 0 x₀ Λ s hsub integrableOn_zero (fun _ _ => le_rfl) (by simpa using hSD) hs hsR

end FurtherProofs.PropertyP.Local
