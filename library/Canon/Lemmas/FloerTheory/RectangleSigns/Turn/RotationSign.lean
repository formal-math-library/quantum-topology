/-
Systems of orientations under whole turns across the strip.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoublePotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Rotation
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.SystemUnique

/-!
# Orientations under whole turns across the strip

The rotation by whole turns commutes with the moves of the height, so it pulls a system of
orientations with the rotated ends back to one with the ends, which differs from any other by one
sign at all heights.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSignSystem.rotated`: the system pulled back.
* `FloerTheory.RectangleSigns.exists_rotation_sign`: **one sign for all heights**.
-/

open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open scoped Real Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {n : ℤ} {φ : Fin 4 → Fin d → ℝ}
  {sgn sgn₂ : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **The system pulled back by the rotation.** -/
theorem IsRectangleSignSystem.rotated (hs : IsRectangleSignSystem (rotatedEnds n φ) sgn₂) :
    IsRectangleSignSystem φ fun H hH B b => sgn₂ H hH (rotatedTerm n B)
      (gaugeBorder hH (isInvertibleGauge_rotationField H d n) b) where
  model H hH :=
    (hs.model H hH).pullback (rotatedTerm n)
      (gaugeSections hH (isInvertibleGauge_rotationField H d n)).symm
      (gaugeFields hH (isInvertibleGauge_rotationField H d n)).symm
      (fun B hB => isRectanglePotential_rotated (by linarith) n hB)
      fun B hB u => by
        rw [← gaugeOperator_rotation_model hH n hB]
        simp [gaugeOperator]
  moved {h} hh {K} hK {g} hg {B} {D} hB hD hDc h0 h1 {b} {b'} {σ} hb hb' hσ := by
    set W := fun H => isInvertibleGauge_rotationField H d n
    set P := (gaugeSections hh (W h)).symm
    set Q := (gaugeFields hh (W h)).symm
    have hD' : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), conjOperator P Q (D τ) =
        moveOperator (hg τ hτ) hh (hK τ hτ)
          (rectangleModelMap (hK τ hτ) (rotatedTerm n (B τ))) := fun τ hτ => by
      rw [hD τ hτ, ← gaugeOperator_rotation_model (hK τ hτ) n (hB τ hτ)]
      exact (moveOperator_gaugeOperator (hg τ hτ) hh (hK τ hτ) (W (K τ)) (W h) _).symm
    refine hs.moved hh hK hg (B := fun τ => rotatedTerm n (B τ))
      (D := fun τ => conjOperator P Q (D τ))
      (fun τ hτ => isRectanglePotential_rotated (by linarith [hK τ hτ]) n (hB τ hτ)) hD'
      (continuousOn_const.clm_comp (hDc.clm_comp continuousOn_const)) h0 h1 ?_ ?_ ?_
    · rw [← gaugeOperator_rotation_model (hK 0 h0) n (hB 0 h0)]
      exact (isRectangleFraming_gaugeBorder _ _).2 hb
    · rw [← gaugeOperator_rotation_model (hK 1 h1) n (hB 1 h1)]
      exact (isRectangleFraming_gaugeBorder _ _).2 hb'
    · rw [moveBorder_gaugeBorder (hg 0 h0) hh (hK 0 h0) (W (K 0)) (W h),
        moveBorder_gaugeBorder (hg 1 h1) hh (hK 1 h1) (W (K 1)) (W h)]
      exact (conjBorderEquiv P Q).transportSign_push (fun _ _ _ _ => trivial) trivial
        (fun t => conjOperator_intertwines P Q (D t)) hσ

/-- **Systems before and after the rotation differ by one sign at all heights.** -/
theorem exists_rotation_sign (hφ : IsGenericEnds φ) (hs : IsRectangleSignSystem φ sgn)
    (hs₂ : IsRectangleSignSystem (rotatedEnds n φ) sgn₂) :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ (H : ℝ) (hH : 1 / 5 ≤ H) (B : ℝ × ℝ → _)
      (b : RectangleBorder d hH),
      IsRectanglePotential H φ B → IsRectangleFraming b (rectangleModelMap hH B) →
        sgn₂ H hH (rotatedTerm n B)
            (gaugeBorder hH (isInvertibleGauge_rotationField H d n) b) =
          η * sgn H hH B b :=
  hs.exists_eq_mul hs₂.rotated hφ

end FloerTheory.RectangleSigns

end
