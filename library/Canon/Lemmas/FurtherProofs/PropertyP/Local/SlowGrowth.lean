/-
Growth of connection forms whose self-dual curvature grows slowly on small balls.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth

/-!
# Slow growth of connection forms

The growth of a form without divergence is compared on balls whose radii decrease like a geometric
series.  If the integrals of the square of the self-dual curvature over balls of radius `s` are at
most a multiple of `s ^ d`, where `d < 1`, so is the energy of the form.

## Main results

* `FurtherProofs.PropertyP.Local.exists_growth_rpow`
-/

open MeasureTheory Metric Set
open scoped ContDiff Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP.Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- **Growth of forms without divergence**, near points where the self-dual part of the curvature is
bounded, up to a small multiple of the curvature, by a function with a growth exponent `d < 1`. -/
theorem exists_growth_rpow {d : ℝ} (hd : 0 < d) (hd1 : d < 1) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (a : E₄ → E₄ →L[ℝ] ℍ[ℝ]) (f : E₄ → ℝ) (x₀ : E₄) (R κ D : ℝ), 0 < R →
      IsCoulombForm a x₀ R κ → κ ≤ ε → IntegrableOn f (ball x₀ R) → (∀ x ∈ ball x₀ R, 0 ≤ f x) →
      (∀ x ∈ ball x₀ R, ∑ i, ‖selfDual (fun j l => formCurvature a x
        (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) i‖ ^ 2 ≤
          ε * ∑ i, ∑ j, ‖formCurvature a x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ^ 2 + f x) →
      ∫ x in ball x₀ R, f x ≤ ε → (∀ s ∈ Ioc 0 R, ∫ x in ball x₀ s, f x ≤ D * s ^ d) →
      ∀ s ∈ Ioc 0 R, ∫ x in ball x₀ s, ((s ^ 2)⁻¹ * ‖components (a x)‖ ^ 2 +
        gradSq (fun y => components (a y)) x) ≤ C * (κ / R ^ d + D) * s ^ d := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hg⟩ := exists_growth one_pos
  obtain ⟨τ, hτ, hτ8, hτC⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 8 ∧ 4 * C₀ * τ ≤ τ ^ d := by
    set τ := min (1 / 8) ((4 * C₀)⁻¹ ^ (1 - d)⁻¹)
    have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
    have h1 : τ ^ (1 - d) ≤ (4 * C₀)⁻¹ :=
      (Real.rpow_le_rpow hτ.le (min_le_right _ _) (by linarith)).trans_eq
        (Real.rpow_inv_rpow (by positivity) (by linarith))
    refine ⟨τ, hτ, min_le_left _ _, ?_⟩
    calc 4 * C₀ * τ = 4 * C₀ * τ ^ (1 - d) * τ ^ d := by
          rw [mul_assoc _ (τ ^ (1 - d)), ← Real.rpow_add hτ, sub_add_cancel, Real.rpow_one]
      _ ≤ 4 * C₀ * (4 * C₀)⁻¹ * τ ^ d := by gcongr
      _ = τ ^ d := by rw [mul_inv_cancel₀ (by positivity), one_mul]
  refine ⟨min ε₀ (ε₀ / (4 * C₀)), (τ ^ 2)⁻¹ * (τ ^ d)⁻¹ * (1 + 4 * C₀ / τ ^ d), by positivity,
    by positivity, ?_⟩
  intro a f x₀ R κ D hR ha hκ hf hf0 hF hfε hfD
  set E : ℝ → ℝ := fun r => ∫ x in ball x₀ r, ((r ^ 2)⁻¹ * ‖components (a x)‖ ^ 2 +
    gradSq (fun y => components (a y)) x)
  have hE0 (r : ℝ) : 0 ≤ E r := integral_nonneg fun x => by
    have := gradSq_nonneg (fun y => components (a y)) x
    positivity
  have hτd : 0 < τ ^ d := Real.rpow_pos_of_pos hτ d
  have hτd1 : τ ^ d ≤ 1 := Real.rpow_le_one hτ.le (by linarith) hd.le
  have hf0' (r : ℝ) (hr : r ≤ R) : 0 ≤ ∫ x in ball x₀ r, f x :=
    setIntegral_nonneg measurableSet_ball fun x hx => hf0 x (ball_subset_ball hr hx)
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((hf0' R le_rfl).trans (hfD R ⟨hR, le_rfl⟩))
    (Real.rpow_pos_of_pos hR d)
  -- from one ball to a smaller one
  have hstep (r : ℝ) (hr : r ∈ Ioc 0 R) (hE : E r ≤ ε₀) :
      E (τ * r) ≤ τ ^ d / 2 * E r + 2 * C₀ * ∫ x in ball x₀ r, f x := by
    have hb : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hr.2
    have hbτ : ball x₀ (τ * r) ⊆ ball x₀ R := (ball_subset_ball (by nlinarith [hr.1])).trans hb
    have key := hg a f x₀ x₀ r (E r) 0 (τ * r) hr.1 ⟨ha.contDiffOn.mono hb,
      ha.integrableOn_sq.mono_set hb, ha.integrableOn_gradSq.mono_set hb,
      fun x hx => ha.sum_fderiv_eq_zero x (hb hx), le_rfl⟩ hE (by rw [one_mul])
      (by rw [one_mul]; exact hf.mono_set hb) (fun x hx => hf0 x (hb (by rwa [one_mul] at hx)))
      (fun x hx => ?_) (mul_pos hτ hr.1) (by nlinarith [hr.1])
    · rw [one_mul] at key
      have hr0 := hr.1
      set F := ∫ x in ball x₀ r, f x
      set B := E r + 0 ^ 2 * r ^ 4 + r / (τ * r) * F with hB
      have h1 : E (τ * r) = ((τ * r) ^ 2)⁻¹ * (∫ x in ball x₀ (τ * r), ‖components (a x)‖ ^ 2) +
          ∫ x in ball x₀ (τ * r), gradSq (fun y => components (a y)) x := by
        rw [← integral_const_mul, ← integral_add ((ha.integrableOn_sq.mono_set hbτ).const_mul _)
          (ha.integrableOn_gradSq.mono_set hbτ)]
      rw [h1]
      calc _ ≤ ((τ * r) ^ 2)⁻¹ * (C₀ * (τ * r) ^ 3 / r * B) + C₀ * (τ * r) / r * B := by
            gcongr
            exacts [key.1, key.2]
        _ = 4 * C₀ * τ / 2 * E r + 2 * C₀ * F := by
            rw [hB]
            field_simp
            ring
        _ ≤ _ := by gcongr; exact hE0 r
    · refine (hF x (hb (by rwa [one_mul] at hx))).trans ?_
      have h1 : min ε₀ (ε₀ / (4 * C₀)) ≤ ε₀ := min_le_left _ _
      rw [zero_pow two_ne_zero, zero_add]
      gcongr
  have hκ0 : 0 ≤ κ := (hE0 R).trans ha.energy_le
  set Q := κ / R ^ d + 4 * C₀ * D / τ ^ d
  have hr (k : ℕ) : τ ^ k * R ∈ Ioc 0 R := ⟨by positivity,
    mul_le_of_le_one_left hR.le (pow_le_one₀ hτ.le (by linarith))⟩
  have hind (k : ℕ) : E (τ ^ k * R) ≤ ε₀ ∧ E (τ ^ k * R) ≤ Q * (τ ^ k * R) ^ d := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      refine ⟨ha.energy_le.trans (hκ.trans (min_le_left _ _)), ha.energy_le.trans ?_⟩
      have : 0 < R ^ d := Real.rpow_pos_of_pos hR d
      rw [add_mul, div_mul_cancel₀ _ this.ne']
      exact le_add_of_nonneg_right (by positivity)
    | succ k ih =>
      have h := hstep _ (hr k) ih.1
      rw [← mul_assoc, ← pow_succ'] at h
      have h1 : ∫ x in ball x₀ (τ ^ k * R), f x ≤ ε₀ / (4 * C₀) :=
        (setIntegral_mono_set hf (ae_restrict_of_forall_mem measurableSet_ball hf0)
          (ball_subset_ball (hr k).2).eventuallyLE).trans (hfε.trans (min_le_right _ _))
      constructor
      · calc _ ≤ 1 / 2 * ε₀ + 2 * C₀ * (ε₀ / (4 * C₀)) := h.trans (by gcongr; exacts [hE0 _, ih.1])
          _ = ε₀ := by
            field_simp
            ring
      · have h2 : 2 * C₀ * D ≤ τ ^ d * Q / 2 := by
          have h3 : τ ^ d * Q / 2 = τ ^ d * (κ / R ^ d) / 2 + 2 * C₀ * D := by
            simp only [Q]
            field_simp
            ring
          rw [h3]
          exact le_add_of_nonneg_left (by positivity)
        have h4 : 0 ≤ (τ ^ k * R) ^ d := by positivity
        calc _ ≤ τ ^ d / 2 * (Q * (τ ^ k * R) ^ d) + 2 * C₀ * (D * (τ ^ k * R) ^ d) :=
              h.trans (by gcongr; exacts [ih.2, hfD _ (hr k)])
          _ ≤ Q * (τ ^ d * (τ ^ k * R) ^ d) := by nlinarith
          _ = _ := by rw [← Real.mul_rpow hτ.le (hr k).1.le, ← mul_assoc, ← pow_succ']
  intro s hs
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near_of_lt_one (div_pos hs.1 hR) ((div_le_one hR).2 hs.2) hτ
    (by linarith)
  rw [lt_div_iff₀ hR, pow_succ', mul_assoc] at hk
  rw [div_le_iff₀ hR] at hk'
  set r := τ ^ k * R
  have hb : ball x₀ s ⊆ ball x₀ r := ball_subset_ball hk'
  have hbR : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (hr k).2
  have hr0 : 0 < r := (hr k).1
  have hi (t : ℝ) : IntegrableOn (fun x => (t ^ 2)⁻¹ * ‖components (a x)‖ ^ 2 +
      gradSq (fun y => components (a y)) x) (ball x₀ r) :=
    ((ha.integrableOn_sq.mono_set hbR).const_mul _).add (ha.integrableOn_gradSq.mono_set hbR)
  have h1 : E s ≤ (τ ^ 2)⁻¹ * E r := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_set (hi s) (ae_of_all _ fun x => ?_) hb.eventuallyLE).trans
      (setIntegral_mono (hi s) ((hi r).const_mul _) fun x => ?_)
    · have := gradSq_nonneg (fun y => components (a y)) x
      positivity
    · have h2 := gradSq_nonneg (fun y => components (a y)) x
      have h3 : (s ^ 2)⁻¹ ≤ (τ ^ 2)⁻¹ * (r ^ 2)⁻¹ := by
        rw [← mul_inv, ← mul_pow]
        gcongr
      have h4 : 1 ≤ (τ ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hτ.le (by linarith))
      rw [mul_add, ← mul_assoc]
      gcongr
      exact le_mul_of_one_le_left h2 h4
  have h2 : r ^ d ≤ (τ ^ d)⁻¹ * s ^ d := by
    rw [le_inv_mul_iff₀ hτd, ← Real.mul_rpow hτ.le hr0.le]
    exact Real.rpow_le_rpow (by positivity) hk.le hd.le
  have h3 : Q ≤ (1 + 4 * C₀ / τ ^ d) * (κ / R ^ d + D) := by
    have h4 : 0 ≤ D + 4 * C₀ / τ ^ d * (κ / R ^ d) := by positivity
    have h5 : (1 + 4 * C₀ / τ ^ d) * (κ / R ^ d + D) =
      Q + (D + 4 * C₀ / τ ^ d * (κ / R ^ d)) := by ring
    linarith
  have hs0 : 0 ≤ s ^ d := Real.rpow_nonneg hs.1.le d
  calc E s ≤ (τ ^ 2)⁻¹ * (Q * ((τ ^ d)⁻¹ * s ^ d)) := h1.trans (by
        gcongr
        exact (hind k).2.trans (by gcongr))
    _ ≤ (τ ^ 2)⁻¹ * ((1 + 4 * C₀ / τ ^ d) * (κ / R ^ d + D) * ((τ ^ d)⁻¹ * s ^ d)) := by gcongr
    _ = _ := by ring

end FurtherProofs.PropertyP.Local
