/-
The sign of a rotation followed by two turns on the potentials.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.CornerRotationSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleModelSign

/-!
# Two turns after a rotation on the potentials

The rotation between the origin and the upper end moves the shift at the upper end to the origin,
which two turns carry to the upper end of the quadruple turned twice.  On the potentials of all
heights their composition carries one system of orientations to another with one sign.

## Main definitions

* `FloerTheory.RectangleSigns.IsDoubleTurnModelSign`: that sign.

## Main results

* `FloerTheory.RectangleSigns.exists_isDoubleTurnModelSign`: **there is one**.
-/

open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open scoped Real Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- At all heights the rotation by `n` whole turns between the origin and the upper end, followed
by two turns, carries the orientation `s` of the potentials to `σ` times the orientation `s'`. -/
def IsDoubleTurnModelSign (n : ℤ) (φ : Fin 4 → Fin d → ℝ)
    (s s' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ) (σ : ℤ) : Prop :=
  ∀ (H : ℝ) (hh : 1 / 5 ≤ H) (B : ℝ × ℝ → RealLinearMaps d) (f : RectangleBorder d hh),
    IsRectanglePotential H φ B → IsRectangleFraming f (rectangleModelMap hh B) →
      s' H hh (doublePotential H (cornerRotatedTerm n (fun _ => Gauge.mulI d) B))
          ((operatorEquiv (doubleSections hh) (doubleTarget (pos_of_fifth_le hh))).push
            (gaugeBorder hh (isInvertibleGauge_cornerRotation hh d n) f)) =
        σ * s H hh B f

variable {n : ℤ} {φ : Fin 4 → Fin d → ℝ}
  {s s' s₂ : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ}

/-- **There is one sign** for the double turn of rotated potentials at all heights. -/
theorem exists_isDoubleTurnModelSign (hφ : IsGenericEnds φ) (hs : IsRectangleSignSystem φ s)
    (hs₂ : IsRectangleSignSystem (cornerRotatedEnds n φ) s₂)
    (hs' : IsRectangleSignSystem (turnedEnds (turnedEnds (cornerRotatedEnds n φ))) s') :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDoubleTurnModelSign n φ s s' σ := by
  obtain ⟨η₂, h₂, e₂⟩ := exists_cornerRotation_sign hφ hs hs₂
  obtain ⟨η₁, h₁, e₁⟩ :=
    exists_doubleTurn_sign_eq_mul (isGenericEnds_cornerRotatedEnds n hφ) hs₂ hs'
  refine ⟨η₁ * η₂, by rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂],
    fun H hh B f hB hf => ?_⟩
  rw [e₁ H hh _ _ (isRectanglePotential_cornerRotated hh n hB) (by
    rw [← gaugeOperator_cornerRotation_model hh n hB]
    exact (isRectangleFraming_gaugeBorder _ _).2 hf), e₂ H hh B f hB hf, mul_assoc]

end FloerTheory.RectangleSigns

end
