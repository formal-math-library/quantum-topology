/-
The sign of the double turn from those of two turns.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.PulledBorder
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoublePotential

/-!
# Two turns and the double turn

The double turn of a height is the turn of the height after the turn of the dual one, on the
potentials, the sections and the right-hand sides.  So when orientations differ by one sign along
the turn for the ends and by one for the ends turned once, they differ along the double turn by
the product.

## Main definitions

* `FloerTheory.RectangleSigns.IsPotentialTurnSign`: the sign of the turn on the potentials.

## Main results

* `FloerTheory.RectangleSigns.doubleTurn_sign_eq`: **the product**.
-/

open Set MeasureTheory SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- At all heights the turn carries the orientation `s` of the potentials with the ends `φ` to
`η` times the orientation `s'`. -/
def IsPotentialTurnSign (φ : Fin 4 → Fin d → ℝ)
    (s s' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ) (η : ℤ) : Prop :=
  ∀ (k : ℝ) (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k) (B : ℝ × ℝ → RealLinearMaps d)
    (f : RectangleBorder d hk'),
    IsRectanglePotential (dualHeight k) φ B → IsRectangleFraming f (rectangleModelMap hk' B) →
      s' k hk (turnedPotential k B) (turnBorder hk hk' f) = η * s (dualHeight k) hk' B f

variable {φ : Fin 4 → Fin d → ℝ}
  {s s₁ s₂ : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ} {η η' : ℤ}

/-- Isomorphisms followed by the inverse of others, carried back by those, are themselves. -/
theorem push_operatorEquiv_trans_symm {W E W' E' W'' E'' : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W'']
    [NormedSpace ℝ W''] [NormedAddCommGroup E''] [NormedSpace ℝ E''] (A : W ≃L[ℝ] W'')
    (C : E ≃L[ℝ] E'') (B : W' ≃L[ℝ] W'') (D : E' ≃L[ℝ] E'') (f : Border W E) :
    (operatorEquiv B D).push ((operatorEquiv (A.trans B.symm) (C.trans D.symm)).push f) =
      (operatorEquiv A C).push f :=
  push_push (operatorEquiv (A.trans B.symm) (C.trans D.symm)) (operatorEquiv B D)
    (operatorEquiv A C) (fun v => D.apply_symm_apply (C v))
    (fun u => congrArg A.symm (B.apply_symm_apply u)) f

/-- The sign of the turn read through any isomorphisms that change sections and fields as it
does, between two heights that are dual. -/
theorem IsPotentialTurnSign.sign_push {k m : ℝ} (h : IsPotentialTurnSign φ s s₁ η)
    (hk : 1 / 5 ≤ k) (hm : 1 / 5 ≤ m) (e : m = dualHeight k)
    (w : IsWeightChange ({0, k} : Finset ℝ) {0, m} (turnStrip k) (turnDeriv k))
    (P : RectangleW d hm ≃L[ℝ] RectangleW d hk) (Q : RectangleE d m ≃L[ℝ] RectangleE d k)
    (hP : ∀ ξ : RectangleW d hm,
      (P ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) =
        changeJets w (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, m} : Finset ℝ))))
    (hQ : ∀ f, Q f = changeFields w (A := fun _ => Gauge.mulI d) (mulI_field_props d).1 f)
    {B : ℝ × ℝ → RealLinearMaps d} {f : RectangleBorder d hm}
    (hB : IsRectanglePotential m φ B) (hf : IsRectangleFraming f (rectangleModelMap hm B)) :
    s₁ k hk (turnedPotential k B) ((operatorEquiv P Q).push f) = η * s m hm B f := by
  subst e
  obtain rfl : P = turnSections hk hm :=
    ContinuousLinearEquiv.ext (funext fun ξ => Subtype.ext (hP ξ))
  obtain rfl : Q = turnTarget (pos_of_fifth_le hk) :=
    ContinuousLinearEquiv.ext (funext fun v => hQ v)
  exact h k hk hm B f hB hf

/-- **The double turn has the product of the signs of two turns.** -/
theorem doubleTurn_sign_eq (h : IsPotentialTurnSign φ s s₁ η)
    (h' : IsPotentialTurnSign (turnedEnds φ) s₁ s₂ η') {H : ℝ} (hH : 1 / 5 ≤ H)
    (hH' : 1 / 5 ≤ dualHeight H) {B : ℝ × ℝ → RealLinearMaps d} {f : RectangleBorder d hH}
    (hB : IsRectanglePotential H φ B) (hf : IsRectangleFraming f (rectangleModelMap hH B)) :
    s₂ H hH (doublePotential H B)
        ((operatorEquiv (doubleSections hH) (doubleTarget (pos_of_fifth_le hH))).push f) =
      η' * η * s H hH B f := by
  have h0 := pos_of_fifth_le hH
  have hd := dualHeight_dualHeight h0
  set P := (doubleSections (d := d) hH).trans (turnSections hH hH').symm
  set Q := (doubleTarget (d := d) h0).trans (turnTarget h0).symm
  have he : EqOn (turnStrip (dualHeight H)) (doubleTurn H ∘ turnBack H) complexStrip :=
    fun z hz => by simp only [Function.comp_apply, doubleTurn, turnStrip_turnBack hz]
  have e₁ := h.sign_push hH' hH hd.symm (isWeightChange_turnStrip_dual h0) P Q
    (fun ξ => changeJets_changeJets (isWeightChange_turnBack h0) (isWeightChange_doubleTurn h0)
      (isWeightChange_turnStrip_dual h0) he _)
    (fun v => changeFields_changeFields (isWeightChange_turnBack h0) (isWeightChange_doubleTurn h0)
      (isWeightChange_turnStrip_dual h0) he (mulI_field_props d).1 (mulI_field_props d).1
      (mulI_field_props d).2 (fun _ _ => rfl) v) hB hf
  have hB₁ : IsRectanglePotential (dualHeight H) (turnedEnds φ)
      (turnedPotential (dualHeight H) B) :=
    isRectanglePotential_turned (dualHeight_pos h0) (by rwa [hd])
  set g : RectangleBorder d hH' := (operatorEquiv P Q).push f
  have hpush : turnBorder hH hH' g =
      (operatorEquiv (doubleSections hH) (doubleTarget h0)).push f :=
    push_operatorEquiv_trans_symm _ _ _ _ f
  have hg : IsRectangleFraming g (rectangleModelMap hH' (turnedPotential (dualHeight H) B)) := by
    refine (isRectangleFraming_turnBorder (hh := hH) hB₁).1 ?_
    rw [← doublePotential_eq_turned, hpush]
    exact (isRectangleFraming_doubleTurned hB).2 hf
  have e₂ := h' H hH hH' _ g hB₁ hg
  rw [← doublePotential_eq_turned, hpush] at e₂
  rw [e₂, e₁, mul_assoc]

end FloerTheory.RectangleSigns

end
