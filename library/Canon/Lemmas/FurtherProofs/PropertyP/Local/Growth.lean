/-
Growth of connection forms in Coulomb gauge with bounded self-dual curvature on small balls.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Decay
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Forms

/-!
# Growth of connection forms

A one-form without divergence on a ball of `ℝ⁴` whose curvature has a bounded self-dual part, up to
a small multiple of the curvature, and whose first derivatives are small in the square mean,
satisfies growth conditions on small balls.

## Main definitions

* `FurtherProofs.PropertyP.Local.components`: the components of a covector.

## Main results

* `FurtherProofs.PropertyP.Local.exists_growth`
-/

open MeasureTheory Metric Set
open scoped ContDiff Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP.Local

variable {a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
  {x : EuclideanSpace ℝ (Fin 4)}

/-- The components of a covector in the standard basis. -/
def components : (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]) →L[ℝ] FormSpace :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm : _ →L[ℝ] FormSpace) ∘L
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.apply ℝ ℍ[ℝ] (EuclideanSpace.single i (1 : ℝ))

@[simp] theorem components_apply (w : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]) (i : Fin 4) :
    components w i = w (EuclideanSpace.single i 1) :=
  rfl

theorem norm_sq_components (w : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]) :
    ‖components w‖ ^ 2 = ∑ i, ‖w (EuclideanSpace.single i 1)‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem pd_components (ha : DifferentiableAt ℝ a x) (k : Fin 4) :
    pd k (fun y => components (a y)) x =
      components (fderiv ℝ a x (EuclideanSpace.single k 1)) := by
  have h := (components.hasFDerivAt (x := a x)).comp x ha.hasFDerivAt
  exact DFunLike.congr_fun h.fderiv _

theorem gradSq_components (ha : DifferentiableAt ℝ a x) :
    gradSq (fun y => components (a y)) x = ∑ i, ∑ j, ‖fderiv ℝ a x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)‖ ^ 2 := by
  simp only [gradSq, pd_components ha, norm_sq_components]

/-- The image of a form without divergence under the deformation operator is the self-dual part of
its exterior derivative. -/
theorem norm_sq_deformation_components (ha : DifferentiableAt ℝ a x)
    (hdiv : ∑ i, fderiv ℝ a x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0) :
    ‖∑ k, deformationSymbol k (pd k (fun y => components (a y)) x)‖ ^ 2 =
      ∑ i, ‖selfDual (fun j l => fderiv ℝ a x (EuclideanSpace.single j 1)
        (EuclideanSpace.single l 1) - fderiv ℝ a x (EuclideanSpace.single l 1)
          (EuclideanSpace.single j 1)) i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, deformationSymbol_apply_zero,
    deformationSymbol_apply_succ, pd_components ha, components_apply, hdiv]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  simp only [selfDual, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem norm_lie_le (p q : ℍ[ℝ]) : ‖⁅p, q⁆‖ ≤ 2 * (‖p‖ * ‖q‖) := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul]
  ring

/-- The curvature is bounded by the derivatives and the square of the form. -/
theorem sum_norm_sq_formCurvature_le (ha : DifferentiableAt ℝ a x) :
    ∑ i, ∑ j, ‖formCurvature a x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 ≤
      8 * gradSq (fun y => components (a y)) x + 8 * ‖components (a x)‖ ^ 4 := by
  have h : ∀ i j,
      ‖formCurvature a x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 ≤
        4 * ‖fderiv ℝ a x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 +
        4 * ‖fderiv ℝ a x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)‖ ^ 2 +
        8 * (‖a x (EuclideanSpace.single i 1)‖ ^ 2 * ‖a x (EuclideanSpace.single j 1)‖ ^ 2) := by
    intro i j
    have h1 := norm_lie_le (a x (EuclideanSpace.single i 1)) (a x (EuclideanSpace.single j 1))
    have h2 := (norm_add_le (fderiv ℝ a x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ a x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
      ⁅a x (EuclideanSpace.single i 1), a x (EuclideanSpace.single j 1)⁆).trans
        (add_le_add (norm_sub_le _ _) h1)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [formCurvature]
    refine h3.trans ?_
    set P := ‖fderiv ℝ a x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
    set Q := ‖fderiv ℝ a x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)‖
    set R := ‖a x (EuclideanSpace.single i 1)‖ * ‖a x (EuclideanSpace.single j 1)‖
    rw [← mul_pow]
    nlinarith [sq_nonneg (P - Q), sq_nonneg (P + Q - 2 * R)]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h i j
  refine h2.trans (le_of_eq ?_)
  rw [gradSq_components ha, show ‖components (a x)‖ ^ 4 = (‖components (a x)‖ ^ 2) ^ 2 by ring,
    norm_sq_components]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two (∑ i, _)]
  rw [Finset.sum_comm (f := fun i j =>
    ‖fderiv ℝ a x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)‖ ^ 2)]
  ring

/-- The image of a form without divergence under the deformation operator is bounded by the
self-dual part of the curvature and the square of the form. -/
theorem norm_sq_deformation_components_le (ha : DifferentiableAt ℝ a x)
    (hdiv : ∑ i, fderiv ℝ a x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0) :
    ‖∑ k, deformationSymbol k (pd k (fun y => components (a y)) x)‖ ^ 2 ≤
      2 * ∑ i, ‖selfDual (fun j l => formCurvature a x (EuclideanSpace.single j 1)
        (EuclideanSpace.single l 1)) i‖ ^ 2 + 96 * ‖components (a x)‖ ^ 4 := by
  set W := ‖components (a x)‖ with hW
  have hle : ∀ i, ‖a x (EuclideanSpace.single i 1)‖ ≤ W := fun i =>
    PiLp.norm_apply_le (components (a x)) i
  have hlie : ∀ i j, ‖⁅a x (EuclideanSpace.single i 1), a x (EuclideanSpace.single j 1)⁆‖ ≤
      2 * W ^ 2 := fun i j => by
    refine (norm_lie_le _ _).trans ?_
    rw [pow_two]
    gcongr
    · exact hle i
    · exact hle j
  rw [norm_sq_deformation_components ha hdiv]
  have h : ∀ i, ‖selfDual (fun j l => fderiv ℝ a x (EuclideanSpace.single j 1)
        (EuclideanSpace.single l 1) - fderiv ℝ a x (EuclideanSpace.single l 1)
          (EuclideanSpace.single j 1)) i‖ ^ 2 ≤
      2 * ‖selfDual (fun j l => formCurvature a x (EuclideanSpace.single j 1)
        (EuclideanSpace.single l 1)) i‖ ^ 2 + 32 * W ^ 4 := by
    intro i
    set X := selfDual (fun j l => formCurvature a x (EuclideanSpace.single j 1)
        (EuclideanSpace.single l 1)) i with hX
    set Y := selfDual (fun j l => ⁅a x (EuclideanSpace.single j 1),
        a x (EuclideanSpace.single l 1)⁆) i with hY
    have h1 : selfDual (fun j l => fderiv ℝ a x (EuclideanSpace.single j 1)
        (EuclideanSpace.single l 1) - fderiv ℝ a x (EuclideanSpace.single l 1)
          (EuclideanSpace.single j 1)) i = X - Y := by
      simp only [hX, hY, selfDual, formCurvature]
      abel
    have h2 : ‖Y‖ ≤ 4 * W ^ 2 := by
      refine (norm_add_le _ _).trans ((add_le_add (hlie _ _) (hlie _ _)).trans_eq ?_)
      ring
    have h3 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le X Y).trans (add_le_add le_rfl h2)) 2
    rw [h1]
    nlinarith [sq_nonneg (‖X‖ - 4 * W ^ 2), h3]
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

/-- A smooth form on the ball of radius `R` about `c` without divergence whose derivatives are
bounded by `κ` in the square mean. -/
structure IsCoulombForm (a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (c : EuclideanSpace ℝ (Fin 4)) (R κ : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ a (ball c R)
  integrableOn_sq : IntegrableOn (fun x => ‖components (a x)‖ ^ 2) (ball c R)
  integrableOn_gradSq : IntegrableOn (gradSq fun x => components (a x)) (ball c R)
  sum_fderiv_eq_zero (x : EuclideanSpace ℝ (Fin 4)) : x ∈ ball c R →
    ∑ i, fderiv ℝ a x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0
  energy_le : ∫ x in ball c R, ((R ^ 2)⁻¹ * ‖components (a x)‖ ^ 2 +
    gradSq (fun y => components (a y)) x) ≤ κ

/-- **Growth of forms without divergence.**  On a ball of `ℝ⁴` let the first derivatives of a form
be small in the square mean, and near `x₀` let the self-dual part of the curvature be bounded, up to
a small multiple of the curvature and an integrable function `f`.  Then on balls of radius `s` about
`x₀` the square mean of the form is at most a multiple of `s ^ 3` and that of its derivatives a
multiple of `s`, up to the integral of `f`. -/
theorem exists_growth {θ : ℝ} (hθ : 0 < θ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
      (f : EuclideanSpace ℝ (Fin 4) → ℝ) (c x₀ : EuclideanSpace ℝ (Fin 4)) (R κ Λ s : ℝ), 0 < R →
      IsCoulombForm a c R κ → κ ≤ ε → ball x₀ (θ * R) ⊆ ball c R →
      IntegrableOn f (ball x₀ (θ * R)) → (∀ x ∈ ball x₀ (θ * R), 0 ≤ f x) →
      (∀ x ∈ ball x₀ (θ * R), ∑ i, ‖selfDual (fun j l => formCurvature a x
        (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) i‖ ^ 2 ≤ Λ ^ 2 +
          ε * ∑ i, ∑ j, ‖formCurvature a x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ^ 2 + f x) →
      0 < s → s ≤ θ * R / 8 →
      ∫ x in ball x₀ s, ‖components (a x)‖ ^ 2 ≤
          C * s ^ 3 / R * (κ + Λ ^ 2 * R ^ 4 + R / s * ∫ x in ball x₀ (θ * R), f x) ∧
        ∫ x in ball x₀ s, gradSq (fun y => components (a y)) x ≤
          C * s / R * (κ + Λ ^ 2 * R ^ 4 + R / s * ∫ x in ball x₀ (θ * R), f x) := by
  obtain ⟨S, hS, hSle⟩ :=
    exists_integral_pow_four_ball_le FormSpace (one_half_pos (α := ℝ)) one_half_lt_one
  simp only [one_div_mul_eq_div] at hSle
  obtain ⟨ε₀, C₀, hε₀, hC₀, hdec⟩ :=
    exists_energy_decay isDiracSymbol_deformationSymbol (K := 128) (by norm_num)
  set T := S * ((θ ^ 2)⁻¹ + 1) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨min (min (ε₀ / 16) 2) (ε₀ / (T + 1)), C₀ * (2 * T / θ + θ ^ 3 / 2 + 2) + 1,
    by positivity, by positivity, ?_⟩
  intro a f c x₀ R κ Λ s hR ⟨ha, hi, hg, hdiv, hN⟩ hκ hsub hf hf0 hF hs hsR
  set ε := min (min (ε₀ / 16) 2) (ε₀ / (T + 1)) with hε
  have hκ0 : 0 ≤ κ := le_trans (integral_nonneg fun x => by
    have := gradSq_nonneg (fun y => components (a y)) x
    positivity) hN
  have hε1 : ε ≤ ε₀ / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : T * ε ≤ ε₀ := by
    have h : ε ≤ ε₀ / (T + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    have h0 : 0 ≤ ε := by positivity
    linarith
  have hb : ContDiffOn ℝ ∞ (fun x => components (a x)) (ball c R) :=
    components.contDiff.comp_contDiffOn ha
  have hρ : 0 < θ * R / 2 := by positivity
  have hsub' : ball x₀ (θ * R / 2) ⊆ ball c R :=
    (ball_subset_ball (by linarith)).trans hsub
  have h4 : ∫ x in ball x₀ (θ * R / 2), ‖components (a x)‖ ^ 4 ≤ (T * κ) ^ 2 := by
    refine (hSle (fun x => components (a x)) x₀ (θ * R) (by positivity) (hb.mono hsub)
      (hi.mono_set hsub) (hg.mono_set hsub)).trans ?_
    have h0 : ∀ x, 0 ≤ ((θ * R) ^ 2)⁻¹ * ‖components (a x)‖ ^ 2 +
        gradSq (fun y => components (a y)) x := fun x => by
      have := gradSq_nonneg (fun y => components (a y)) x
      positivity
    refine pow_le_pow_left₀ (mul_nonneg hS (integral_nonneg h0)) ?_ 2
    rw [hT, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hN
      (by positivity))) hS
    rw [← integral_const_mul]
    refine (setIntegral_mono_set ((hi.const_mul _).add hg) (ae_of_all _ h0)
      hsub.eventuallyLE).trans (integral_mono ((hi.const_mul _).add hg)
        (((hi.const_mul _).add hg).const_mul _) fun x => ?_)
    have h1 := gradSq_nonneg (fun y => components (a y)) x
    have h2 : 0 ≤ (R ^ 2)⁻¹ * ‖components (a x)‖ ^ 2 := by positivity
    have h3 : 0 ≤ (θ ^ 2)⁻¹ := by positivity
    simp only [Pi.add_apply]
    rw [mul_pow, mul_inv, mul_assoc]
    nlinarith [mul_nonneg h3 h1]
  have h4i : IntegrableOn (fun x => ‖components (a x)‖ ^ 4) (ball x₀ (θ * R / 2)) := by
    have h : closedBall x₀ (θ * R / 2) ⊆ ball c R :=
      (closedBall_subset_ball (by linarith)).trans hsub
    exact (((hb.continuousOn.mono h).norm.pow 4).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hρR : ball x₀ (θ * R / 2) ⊆ ball x₀ (θ * R) := ball_subset_ball (by linarith)
  have key := hdec (fun x => components (a x)) (fun x => 2 * f x) x₀ (θ * R / 2) (2 * Λ) (T * κ)
    (hb.mono hsub') hρ h4i ((hf.mono_set hρR).const_mul 2)
    (fun x hx => mul_nonneg zero_le_two (hf0 x (hρR hx))) (by positivity)
    ((mul_le_mul_of_nonneg_left hκ hT0).trans hε3) (fun x hx => ?_) h4 s hs (by linarith)
  · set Z := ∫ x in ball x₀ (θ * R), f x
    have hZ : 0 ≤ Z := setIntegral_nonneg measurableSet_ball hf0
    have hZ' : s⁻¹ * ∫ x in ball x₀ (θ * R / 2), 2 * f x ≤ 2 * (Z / s) := by
      have h : ∫ x in ball x₀ (θ * R / 2), f x ≤ Z := setIntegral_mono_set hf
        (ae_restrict_of_forall_mem measurableSet_ball hf0) hρR.eventuallyLE
      rw [integral_const_mul, inv_mul_eq_div, mul_div_assoc]
      gcongr
    set B := κ + Λ ^ 2 * R ^ 4 + R / s * Z
    have h1 : T * κ / (θ * R / 2) + (2 * Λ) ^ 2 * (θ * R / 2) ^ 3 +
        s⁻¹ * ∫ x in ball x₀ (θ * R / 2), 2 * f x ≤ (2 * T / θ + θ ^ 3 / 2 + 2) / R * B := by
      have h2 : (2 * T / θ + θ ^ 3 / 2 + 2) / R * B =
          T * κ / (θ * R / 2) + (2 * Λ) ^ 2 * (θ * R / 2) ^ 3 + 2 * (Z / s) +
            ((2 * T / θ + 2) * (Λ ^ 2 * R ^ 3) + (θ ^ 3 / 2 + 2) * (κ / R) +
              (2 * T / θ + θ ^ 3 / 2) * (Z / s)) := by
        simp only [B]
        field_simp
        ring
      rw [h2]
      have h3 : 0 ≤ (2 * T / θ + 2) * (Λ ^ 2 * R ^ 3) + (θ ^ 3 / 2 + 2) * (κ / R) +
        (2 * T / θ + θ ^ 3 / 2) * (Z / s) := by positivity
      linarith
    have h2 : 0 ≤ B / R := by positivity
    refine ⟨key.1.trans ?_, key.2.trans ?_⟩
    · calc _ ≤ C₀ * s ^ 3 * ((2 * T / θ + θ ^ 3 / 2 + 2) / R * B) := by gcongr
        _ ≤ C₀ * s ^ 3 * ((2 * T / θ + θ ^ 3 / 2 + 2) / R * B) + s ^ 3 * (B / R) :=
            le_add_of_nonneg_right (by positivity)
        _ = _ := by ring
    · calc _ ≤ C₀ * s * ((2 * T / θ + θ ^ 3 / 2 + 2) / R * B) := by gcongr
        _ ≤ C₀ * s * ((2 * T / θ + θ ^ 3 / 2 + 2) / R * B) + s * (B / R) :=
            le_add_of_nonneg_right (by positivity)
        _ = _ := by ring
  · have hd : DifferentiableAt ℝ a x :=
      (ha.contDiffAt (isOpen_ball.mem_nhds (hsub' hx))).differentiableAt (by simp)
    have h1 := norm_sq_deformation_components_le hd (hdiv x (hsub' hx))
    have h2 := hF x (ball_subset_ball (by linarith) hx)
    have h3 := sum_norm_sq_formCurvature_le hd
    have h5 := gradSq_nonneg (fun y => components (a y)) x
    have h6 : 0 ≤ ‖components (a x)‖ ^ 4 := by positivity
    have h0 : 0 ≤ ε := by positivity
    have h7 := mul_le_mul_of_nonneg_left h3 h0
    have h8 := mul_le_mul_of_nonneg_right hε1 h5
    have h9 := mul_le_mul_of_nonneg_right hε2 h6
    nlinarith [sq_nonneg Λ]

end FurtherProofs.PropertyP.Local
