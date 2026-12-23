/-
Systems of orientations under whole turns between the origin and the upper end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.CornerRotatedTerm
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoublePotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.SystemUnique

/-!
# Orientations under whole turns between the origin and the upper end

The rotation between the origin and the upper end does not see moves of the height, so it pulls a
system of orientations with the rotated ends back to one with the ends, which differs from any
other by one sign at all heights.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSignSystem.cornerRotated`: the system pulled back.
* `FloerTheory.RectangleSigns.exists_cornerRotation_sign`: **one sign for all heights**.
-/

open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open scoped Real Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {n : ℤ} {φ : Fin 4 → Fin d → ℝ} {h H : ℝ} {g : ℝ → ℝ}
  {sgn sgn₂ : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **A move carries an operator in the rotation to the moved one in the rotation.** -/
theorem moveOperator_cornerRotation (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H)
    (n : ℤ) (D : RectangleW d hH →L[ℝ] RectangleE d H) :
    moveOperator hg hh hH (gaugeOperator hH (isInvertibleGauge_cornerRotation hH d n) D) =
      conjOperator (gaugeSections hh (isInvertibleGauge_cornerRotation hh d n)).symm
        (gaugeFields hh (isInvertibleGauge_cornerRotation hh d n)).symm
        (moveOperator hg hh hH D) := by
  have key : ∀ {G : ℝ × ℝ → RealLinearMaps d} (W : IsInvertibleGauge h G),
      G = (fun x => cornerRotation d n (movePoint g x)) →
      moveOperator hg hh hH (gaugeOperator hH (isInvertibleGauge_cornerRotation hH d n) D) =
        conjOperator (gaugeSections hh W).symm (gaugeFields hh W).symm
          (moveOperator hg hh hH D) := fun W e => by
    subst e
    exact moveOperator_gaugeOperator hg hh hH _ W D
  exact key _ (funext fun x => (cornerRotation_movePoint n hg x).symm)

/-- **A move carries a border in the rotation to the moved one in the rotation.** -/
theorem moveBorder_cornerRotation (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H)
    (n : ℤ) (b : RectangleBorder d hH) :
    moveBorder hg hh hH (gaugeBorder hH (isInvertibleGauge_cornerRotation hH d n) b) =
      conjBorder (gaugeSections hh (isInvertibleGauge_cornerRotation hh d n)).symm
        (gaugeFields hh (isInvertibleGauge_cornerRotation hh d n)).symm
        (moveBorder hg hh hH b) := by
  have key : ∀ {G : ℝ × ℝ → RealLinearMaps d} (W : IsInvertibleGauge h G),
      G = (fun x => cornerRotation d n (movePoint g x)) →
      moveBorder hg hh hH (gaugeBorder hH (isInvertibleGauge_cornerRotation hH d n) b) =
        conjBorder (gaugeSections hh W).symm (gaugeFields hh W).symm
          (moveBorder hg hh hH b) := fun W e => by
    subst e
    exact moveBorder_gaugeBorder hg hh hH _ W b
  exact key _ (funext fun x => (cornerRotation_movePoint n hg x).symm)

/-- **The system pulled back by the rotation.** -/
theorem IsRectangleSignSystem.cornerRotated
    (hs : IsRectangleSignSystem (cornerRotatedEnds n φ) sgn₂) :
    IsRectangleSignSystem φ fun H hH B b =>
      sgn₂ H hH (cornerRotatedTerm n (fun _ => Gauge.mulI d) B)
        (gaugeBorder hH (isInvertibleGauge_cornerRotation hH d n) b) where
  model H hH :=
    (hs.model H hH).pullback (cornerRotatedTerm n fun _ => Gauge.mulI d)
      (gaugeSections hH (isInvertibleGauge_cornerRotation hH d n)).symm
      (gaugeFields hH (isInvertibleGauge_cornerRotation hH d n)).symm
      (fun B hB => isRectanglePotential_cornerRotated hH n hB)
      fun B hB u => by
        rw [← gaugeOperator_cornerRotation_model hH n hB]
        simp [gaugeOperator]
  moved {h} hh {K} hK {g} hg {B} {D} hB hD hDc h0 h1 {b} {b'} {σ} hb hb' hσ := by
    set P := (gaugeSections hh (isInvertibleGauge_cornerRotation hh d n)).symm
    set Q := (gaugeFields hh (isInvertibleGauge_cornerRotation hh d n)).symm
    have hD' : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), conjOperator P Q (D τ) =
        moveOperator (hg τ hτ) hh (hK τ hτ) (rectangleModelMap (hK τ hτ)
          (cornerRotatedTerm n (fun _ => Gauge.mulI d) (B τ))) := fun τ hτ => by
      rw [hD τ hτ, ← gaugeOperator_cornerRotation_model (hK τ hτ) n (hB τ hτ)]
      exact (moveOperator_cornerRotation (hg τ hτ) hh (hK τ hτ) n _).symm
    refine hs.moved hh hK hg (B := fun τ => cornerRotatedTerm n (fun _ => Gauge.mulI d) (B τ))
      (D := fun τ => conjOperator P Q (D τ))
      (fun τ hτ => isRectanglePotential_cornerRotated (hK τ hτ) n (hB τ hτ)) hD'
      (continuousOn_const.clm_comp (hDc.clm_comp continuousOn_const)) h0 h1 ?_ ?_ ?_
    · rw [← gaugeOperator_cornerRotation_model (hK 0 h0) n (hB 0 h0)]
      exact (isRectangleFraming_gaugeBorder _ _).2 hb
    · rw [← gaugeOperator_cornerRotation_model (hK 1 h1) n (hB 1 h1)]
      exact (isRectangleFraming_gaugeBorder _ _).2 hb'
    · rw [moveBorder_cornerRotation (hg 0 h0) hh (hK 0 h0) n b,
        moveBorder_cornerRotation (hg 1 h1) hh (hK 1 h1) n b']
      exact (conjBorderEquiv P Q).transportSign_push (fun _ _ _ _ => trivial) trivial
        (fun t => conjOperator_intertwines P Q (D t)) hσ

/-- **Systems before and after the rotation differ by one sign at all heights.** -/
theorem exists_cornerRotation_sign (hφ : IsGenericEnds φ) (hs : IsRectangleSignSystem φ sgn)
    (hs₂ : IsRectangleSignSystem (cornerRotatedEnds n φ) sgn₂) :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ (H : ℝ) (hH : 1 / 5 ≤ H) (B : ℝ × ℝ → _)
      (b : RectangleBorder d hH),
      IsRectanglePotential H φ B → IsRectangleFraming b (rectangleModelMap hH B) →
        sgn₂ H hH (cornerRotatedTerm n (fun _ => Gauge.mulI d) B)
            (gaugeBorder hH (isInvertibleGauge_cornerRotation hH d n) b) =
          η * sgn H hH B b :=
  hs.exists_eq_mul hs₂.cornerRotated hφ

end FloerTheory.RectangleSigns

end
