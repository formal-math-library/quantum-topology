/-
The oscillation on a convex set of a map whose differential satisfies a growth condition.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Morrey

/-!
# Oscillation on convex sets

A map on a bounded convex set of Euclidean four-space whose differential satisfies the growth
condition of Morrey's lemma is nearly constant.

## Main results

* `FurtherProofs.PropertyP.exists_norm_sub_le_of_growth_of_convex`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Oscillation**: a map on a convex set of diameter at most two which contains a ball of fixed
radius varies at most by a multiple of the constant of the growth condition. -/
theorem exists_norm_sub_le_of_growth_of_convex (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧
      ∀ {D : Set (EuclideanSpace ℝ (Fin 4))} {u : EuclideanSpace ℝ (Fin 4) → V}
        {u' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] V}
        {z : EuclideanSpace ℝ (Fin 4)} {K : ℝ}, Convex ℝ D → MeasurableSet D → ball z r ⊆ D →
      (∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ 2) → (∀ x ∈ D, HasFDerivWithinAt u (u' x) D x) →
      ContinuousOn u' D → 0 ≤ K →
      (∀ x ∈ D, ∀ s ∈ Ioo (0 : ℝ) 2,
        ∫⁻ y in D ∩ closedBall x s, ‖u' y‖ₑ ^ 2 ≤ ENNReal.ofReal (K ^ 2 * s ^ 3)) →
      ∀ x ∈ D, ∀ y ∈ D, ‖u x - u y‖ ≤ C * K := by
  set m := volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (1 / 2 : ℝ)
  set b := volume (ball (0 : EuclideanSpace ℝ (Fin 4)) r)
  have hm1 : m ≠ 0 := (ENNReal.rpow_pos (measure_ball_pos _ _ one_pos) measure_ball_lt_top.ne).ne'
  have hm2 : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  have hb1 : b ≠ 0 := (measure_ball_pos _ _ hr).ne'
  have hb2 : b ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨4 * 2 ^ (9 / 2 : ℝ) * (m / b).toReal, mul_pos (by positivity)
    (ENNReal.toReal_pos (ENNReal.div_pos hm1 hb2).ne' (ENNReal.div_ne_top hm2 hb1)), ?_⟩
  intro D u u' z K hD hDm hz h2 hu hu' hK hg x hx y hy
  have hx' (x) (hx : x ∈ D) : ∫⁻ ξ in D, ‖u ξ - u x‖ₑ ≤
      ENNReal.ofReal (2 * K * 2 ^ (9 / 2 : ℝ)) * m :=
    setLIntegral_enorm_sub_le_of_growth hD hDm (h2 x hx) hu hu' hx hK two_pos (hg x hx)
  have hDu : ContinuousOn u D := fun ξ hξ => (hu ξ hξ).continuousWithinAt
  have key : ‖u x - u y‖ₑ * b ≤ ENNReal.ofReal (4 * K * 2 ^ (9 / 2 : ℝ)) * m :=
    calc ‖u x - u y‖ₑ * b ≤ ‖u x - u y‖ₑ * volume D := by
          gcongr
          exact (Measure.addHaar_ball_center volume z r).symm.trans_le (measure_mono hz)
      _ = ∫⁻ _ in D, ‖u x - u y‖ₑ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ξ in D, ‖u ξ - u x‖ₑ + ‖u ξ - u y‖ₑ := by
          gcongr with ξ
          rw [← enorm_neg (u ξ - u x), neg_sub]
          exact (by rw [sub_add_sub_cancel] : u x - u y = (u x - u ξ) + (u ξ - u y)) ▸
            enorm_add_le _ _
      _ = (∫⁻ ξ in D, ‖u ξ - u x‖ₑ) + ∫⁻ ξ in D, ‖u ξ - u y‖ₑ :=
          lintegral_add_left' ((hDu.sub continuousOn_const).enorm.aemeasurable hDm) _
      _ ≤ _ := (add_le_add (hx' x hx) (hx' y hy)).trans_eq (by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf)
  have key2 : ‖u x - u y‖ₑ ≤ ENNReal.ofReal (4 * K * 2 ^ (9 / 2 : ℝ)) * (m / b) := by
    rw [← mul_div_assoc]
    exact ENNReal.le_div_iff_mul_le (Or.inl hb1) (Or.inl hb2) |>.2 key
  have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.div_ne_top hm2 hb1)) key2
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h6
  exact h6.trans_eq (by ring)

end FurtherProofs.PropertyP
