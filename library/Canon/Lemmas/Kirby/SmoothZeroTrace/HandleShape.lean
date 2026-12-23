/-
The shape of the 2-handle next to a solid ring in the unit ball.
-/
import Canon.Lemmas.Kirby.DualHandles.Handle

/-!
# The 2-handle next to a solid ring

The handle of a 0-trace with a smooth corner has the coordinates `Kirby.DualHandles.handlePoint`.
Here their properties are put together, in the coordinates of `ℝ⁴`.

## Main results

* `Kirby.DualHandles.exists_ring_bijOn_handlePoint`.
-/

open Set Metric Filter Function
open scoped Topology ContDiff

namespace Kirby.DualHandles

/-- The squared norm of the first complex coordinate. -/
theorem norm_zPart_sq (x : EuclideanSpace ℝ (Fin 4)) : ‖zPart x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [zPart, toR4_symm_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The squared norm of the second complex coordinate. -/
theorem norm_wPart_sq (x : EuclideanSpace ℝ (Fin 4)) : ‖wPart x‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
  rw [wPart, toR4_symm_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- **The 2-handle next to a solid ring in the unit ball.**  The ring
`x₂² + x₃² ≤ c (x₀² + x₁²)` is a smooth copy of `S¹ × D³` in the ball, equal to the ball where
`1/4 ≤ x₀² + x₁²`.  The map `handlePoint` carries `D² × D²` homeomorphically onto the rest of the
ball with its boundary, the part `‖a‖ = 1` to the ring and the part `‖b‖ = 1` to the sphere.  It is
smooth with bijective differential off the torus `‖a‖ = ‖b‖ = 1`, along which the boundary of the
ring leaves the sphere. -/
theorem exists_ring_bijOn_handlePoint :
    ∃ c : ℝ → ℝ, ContDiffOn ℝ ∞ c (Ioi 0) ∧ (∀ s, 1 / 4 ≤ s → c s = 1 - s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, 0 < c s ↔ 1 / 16 < s) ∧ 0 < deriv c (1 / 16) ∧
      ContinuousOn handlePoint (closedBall 0 1 ×ˢ closedBall 0 1) ∧
      BijOn handlePoint (closedBall 0 1 ×ˢ closedBall 0 1)
        {x | ‖x‖ ≤ 1 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 4 ∧ c (x 0 ^ 2 + x 1 ^ 2) ≤ x 2 ^ 2 + x 3 ^ 2} ∧
      ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
        (‖a‖ = 1 ↔ c (handlePoint (a, b) 0 ^ 2 + handlePoint (a, b) 1 ^ 2) =
          handlePoint (a, b) 2 ^ 2 + handlePoint (a, b) 3 ^ 2) ∧
        (‖b‖ = 1 ↔ ‖handlePoint (a, b)‖ = 1) ∧
        (¬(‖a‖ = 1 ∧ ‖b‖ = 1) →
          ContDiffAt ℝ ∞ handlePoint (a, b) ∧ Bijective (fderiv ℝ handlePoint (a, b))) := by
  have hc : ∀ x : EuclideanSpace ℝ (Fin 4), cap √(x 0 ^ 2 + x 1 ^ 2) = cap ‖zPart x‖ := fun x => by
    rw [← norm_zPart_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨fun s => cap √s, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_,
    continuousOn_handlePoint, ?_, fun a b ha hb => ⟨?_, ?_, fun h =>
      contDiffAt_and_bijective_handlePoint ha hb h⟩⟩
  · exact (contDiff_cap.contDiffAt.comp s
      (contDiffAt_id.sqrt (ne_of_gt (show (0 : ℝ) < s from hs)))).contDiffWithinAt
  · show cap √s = 1 - s
    rw [cap_eq, Real.sq_sqrt (by linarith)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · have h1 : √s < 1 := (Real.sqrt_lt' one_pos).2 (by linarith [hs.2])
    refine ⟨fun h => ?_, fun h => cap_pos (Real.lt_sqrt_of_sq_lt (by linarith)) h1⟩
    by_contra hle
    have h4 : √s ≤ 1 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    rcases h4.lt_or_eq with h4 | h4
    · exact h.not_gt (cap_neg (Real.sqrt_nonneg s) (Or.inl h4))
    · have h0 : cap √s = 0 := by rw [cap, h4, bump_quarter, sub_self, mul_zero]
      exact h.ne' h0
  · have hs : √(1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hb : HasDerivAt bumpSlope (deriv bumpSlope (1 / 4)) (1 / 4) :=
      ((contDiff_bumpSlope.differentiable (by simp)) _).hasDerivAt
    have hcap : HasDerivAt cap (15 / 16 * bumpSlope (1 / 4)) (1 / 4) := by
      have h := (((hasDerivAt_pow 2 (1 / 4 : ℝ)).const_sub 1).mul
        (((hasDerivAt_id' (1 / 4 : ℝ)).sub_const (1 / 4)).mul hb))
      have e : cap = (fun r => (1 - r ^ 2)) * ((fun r => r - 1 / 4) * bumpSlope) := by
        funext r
        simp only [Pi.mul_apply, sub_mul_bumpSlope, cap]
      rw [e]
      exact h.congr_deriv (by simp only [Pi.mul_apply]; ring)
    have h := (hs ▸ hcap).comp (1 / 16 : ℝ) (Real.hasDerivAt_sqrt (by norm_num))
    show 0 < deriv (cap ∘ Real.sqrt) (1 / 16)
    rw [h.deriv, hs]
    have := bumpSlope_pos (1 / 4)
    positivity
  · have himage : handlePoint '' (closedBall 0 1 ×ˢ closedBall 0 1) = {x | ‖x‖ ≤ 1 ∧
        x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 4 ∧ cap √(x 0 ^ 2 + x 1 ^ 2) ≤ x 2 ^ 2 + x 3 ^ 2} := by
      rw [image_handlePoint]
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, mem_interior_ring_iff, not_lt, hc, norm_wPart_sq,
        ← norm_zPart_sq, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        sq_le_sq₀ (norm_nonneg _) (by norm_num)]
    exact himage ▸ injOn_handlePoint.bijOn_image
  · have h := handlePoint_mem_ring_iff (q := (a, b)) ha hb
    have h' := (cap_le_norm_wPart_handlePoint (q := (a, b)) ha hb).1
    beta_reduce
    rw [hc, ← norm_wPart_sq]
    exact h.symm.trans ⟨fun h => h'.antisymm h, fun h => h.ge⟩
  · have hw := norm_wPart_handlePoint (q := (a, b)) ha hb
    have hr := norm_zPart_handlePoint_le (q := (a, b)) ha hb
    have h1 : 0 < 1 - ‖zPart (handlePoint (a, b))‖ ^ 2 := by
      nlinarith [norm_nonneg (zPart (handlePoint (a, b)))]
    have hb1 : blend (‖a‖ ^ 2) 1 = 1 := by rw [blend, lowHeight_of_one_le le_rfl]; ring
    have hinj := (blend_strictMono (sq_nonneg ‖a‖) (pow_le_one₀ (norm_nonneg a) ha)).injOn
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg b) two_ne_zero,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg (handlePoint (a, b))) two_ne_zero, norm_sq_eq, hw]
    refine ⟨fun h => ?_, fun h => hinj ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg b) hb⟩
      ⟨zero_le_one, le_rfl⟩ ?_⟩
    · show _ + _ * blend (‖a‖ ^ 2) (‖b‖ ^ 2) = 1
      rw [h, hb1]
      ring
    · rw [hb1]
      exact mul_left_cancel₀ h1.ne' (by linarith)

end Kirby.DualHandles
