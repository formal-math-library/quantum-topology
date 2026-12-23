/-
The ball and the thin handle of the rounded trace agree on the attaching region.
-/
import Canon.Lemmas.Kirby.ZeroTrace.RadialBall
import Canon.Lemmas.Kirby.ZeroTrace.ThinHandle
import Canon.Lemmas.Kirby.ZeroTrace.ThinTube

/-!
# The attaching region of the thin handle

The thin handle of the rounded trace of a tube `T` is attached to the ball, stretched along its
rays, along the tube `Kirby.thinTube T`.

## Main results

* `Kirby.radialBall_thinTube`
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace Kirby

open DualHandles HandleRounding

/-- The edge in the directions of the attaching region of the thin handle. -/
theorem edge_thinFactor {p : ℂ} (hp : ‖p‖ ≤ 1) :
    edge (Manifold.radialMap thinFactor p) = thinDepth (‖p‖ ^ 2) := by
  have h0 : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
  have h1 : ‖p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hp
  have hd := thinDepth_pos h0
  have hr := (lowRad_mem h0).1
  have hr' := (lowRad_le_half_iff h0).2 h1
  have hn : thinDepth (‖p‖ ^ 2) * ‖Manifold.radialMap thinFactor p‖ =
      √(lowSlope (‖p‖ ^ 2)) * ‖p‖ := by
    rw [Manifold.radialMap, norm_smul, Real.norm_of_nonneg (thinFactor_pos h0).le, thinFactor,
      ← mul_assoc, mul_div_cancel₀ _ hd.ne']
  have hs : (thinDepth (‖p‖ ^ 2) * ‖Manifold.radialMap thinFactor p‖) ^ 2 =
      lowHeight (‖p‖ ^ 2) := by
    rw [hn, mul_pow, Real.sq_sqrt (lowSlope_pos (by linarith)).le, mul_comm,
      mul_lowSlope (by linarith)]
  have hle : thinDepth (‖p‖ ^ 2) * ‖Manifold.radialMap thinFactor p‖ ≤ 1 :=
    (sq_le_one_iff₀ (by positivity)).1 (hs.trans_le (lowHeight_le_one _))
  refine edge_eq_of_edgeEq ⟨?_, ?_⟩ ?_
  · rw [thinDepth]
    linarith
  · rw [thinDepth]
    linarith
  · rw [edgeEq_of_le]
    · show bump ((4 - 2 * thinDepth (‖p‖ ^ 2)) / 3) + (thinDepth (‖p‖ ^ 2) * _) ^ 2 - 1 = 0
      rw [hs, lowHeight, thinDepth]
      ring_nf
    · show thinDepth (‖p‖ ^ 2) * (_ - 1) ≤ _
      rw [mul_sub, mul_one]
      have : thinDepth (‖p‖ ^ 2) = 2 - 3 / 2 * lowRad (‖p‖ ^ 2) := rfl
      linarith

variable {n : ℕ} [NeZero n] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The thin handle is attached to the stretched ball along its tube.** -/
theorem radialBall_thinTube (T : Knot.Tube K) (i : Fin n) (t : ℝ) {p : ℂ} (hp : ‖p‖ ≤ 1) :
    radialBall T (thinTube T i (t, p)) = thinHandle T i (lowPoint ((Circle.exp t : ℂ), p)) := by
  have h : thinTube T i (t, p) = T i (t, Manifold.radialMap thinFactor p) := rfl
  rw [h, radialBall_tube, edge_thinFactor hp, thinHandle, thinCoord_lowPoint (Circle.norm_coe _)]
  have e1 : 2 - thinDepth (‖p‖ ^ 2) = 3 / 2 * lowRad (‖p‖ ^ 2) := by rw [thinDepth]; ring
  have e2 : thinDepth (‖p‖ ^ 2) • Manifold.radialMap thinFactor p = √(lowSlope (‖p‖ ^ 2)) • p := by
    rw [Manifold.radialMap, smul_smul, thinFactor,
      mul_div_cancel₀ _ (thinDepth_pos (sq_nonneg _)).ne']
  rw [e1, e2]

end Kirby

end
