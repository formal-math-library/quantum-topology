/-
The effective action of two arcs glued to one.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalBoundary
import Canon.Lemmas.FurtherNotions.BVBFV.GluedAction
import Canon.Lemmas.FurtherNotions.BVBFV.Arcs

/-!
# The action of two glued arcs

The effective action of an arc with `𝔸` at the left end and `𝔹` at the right end is
`𝔹 (1) 𝔸 (0)`.  Two such arcs glue to one, and the glued action is the same product.

## Main results

* `FurtherNotions.GluedState.effectiveAction_arc`
* `FurtherNotions.GluedState.gluedAction_arcs`
-/

open scoped Manifold ContDiff
open Module Set Manifold
open BVBFV IntervalModel IntervalPropagator IntervalBoundary

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

/-- The action of an arc is `𝔹 (1) 𝔸 (0)`. -/
theorem effectiveAction_arc (β : formsOn arc arc.bPart 0)
    (α : formsOn arc arc.aPart 0) :
    effectiveAction mixedGauge [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inl 0), α⟩] =
      β.1 pointOne ![] * α.1 pointZero ![] := by
  set b := β.1 pointOne ![] with hb
  set a := α.1 pointZero ![] with ha
  have hβ : β.1 = endFun 0 b := by
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    rcases p with p | p
    · exact congrArg (fun T : EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ => T v)
        (β.2.2 (Sum.inl p : Ends) fun h => h ⟨p, rfl⟩)
    · obtain rfl : p = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) p 0
      exact congrArg (β.1 pointOne) (Subsingleton.elim v ![])
  have hα : α.1 = endFun a 0 := by
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    rcases p with p | p
    · obtain rfl : p = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) p 0
      exact congrArg (α.1 pointZero) (Subsingleton.elim v ![])
    · exact congrArg (fun T : EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ => T v)
        (α.2.2 (Sum.inr p : Ends) fun ⟨_, h⟩ => Sum.inl_ne_inr h)
  simp only [effectiveAction, orderedAction]
  rw [mul_zero, add_zero, hβ, hα]
  refine (congrArg ((-1 : ℝ) ^ (0 + 1) * (-1) ^ ((0 + 0) * (1 + 0)) * ·)
    (integral_kernel leftEnd mixedGauge.propagator a b)).trans ?_
  show (-1 : ℝ) ^ (0 + 1) * (-1) ^ ((0 + 0) * (1 + 0)) *
    -(IntervalForms.stepAffine 0 0 0 ((1 : unitInterval), (0 : unitInterval)) * (b * a)) = _
  simp [IntervalForms.stepAffine]

/-- In the other order it changes its sign, the two fields being odd. -/
theorem effectiveAction_arc_swap (β : formsOn arc arc.bPart 0)
    (α : formsOn arc arc.aPart 0) :
    effectiveAction mixedGauge [⟨Sum.inr (Sum.inl 0), α⟩, ⟨Sum.inr (Sum.inr 0), β⟩] =
      -(β.1 pointOne ![] * α.1 pointZero ![]) := by
  have h := effectiveAction_arc β α
  simp only [effectiveAction, orderedAction, mul_zero, add_zero] at h
  simp only [effectiveAction, orderedAction, zero_add]
  refine (congrArg₂ (· * ·) (show _ = (-1 : ℝ) from ?_) h).trans (neg_one_mul _)
  show koszulSign ℝ ((1 : ℤ) - (0 : ℕ)) (((0 : ℕ) : ℤ) - 1 - (0 : ℕ)) = -1
  simp [koszulSign]

/-- **The glued action of two arcs is that of an arc.** -/
theorem gluedAction_arcs
    (β : formsOn gluedArc gluedArc.bPart 0)
    (α : formsOn gluedArc gluedArc.aPart 0) :
    gluedAction arcs mixedGauge mixedGauge
        [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inl 0), α⟩] =
      β.1 pointOne ![] * α.1 pointZero ![] := by
  obtain ⟨hβ₀, hβ⟩ := arcs.restrict_spec arcs.outer_bPart_left arcs.outer_bPart_right β
  obtain ⟨hα₀, hα⟩ := arcs.restrict_spec arcs.outer_aPart_left arcs.outer_aPart_right α
  set β₁ := arcs.restrictLeft arcs.outer_bPart_left 0 β
  set β₂ := arcs.restrictRight arcs.outer_bPart_right 0 β
  set α₁ := arcs.restrictLeft arcs.outer_aPart_left 0 α
  set α₂ := arcs.restrictRight arcs.outer_aPart_right 0 α
  have hval : ∀ (T : EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ), T = 0 → T ![] = 0 := fun T h => by
    rw [h]
    rfl
  have h₁ : effectiveAction mixedGauge [⟨Sum.inr (Sum.inr 0), β₁⟩, ⟨Sum.inr (Sum.inl 0), α₁⟩] = 0 :=
    (effectiveAction_arc β₁ α₁).trans (mul_eq_zero_of_left
      (hval _ (hβ₀ (0 : EuclideanSpace ℝ (Fin 0))).1) _)
  have h₂ : effectiveAction mixedGauge [⟨Sum.inr (Sum.inr 0), β₂⟩, ⟨Sum.inr (Sum.inl 0), α₂⟩] = 0 :=
    (effectiveAction_arc β₂ α₂).trans (mul_eq_zero_of_right _
      (hval _ (hα₀ (0 : EuclideanSpace ℝ (Fin 0))).2))
  have h₃ : joiningAction arcs mixedGauge mixedGauge ⟨Sum.inr (Sum.inr 0), β₁⟩
      ⟨Sum.inr (Sum.inl 0), α₂⟩ = 0 := by
    refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_
    show (0 : ℝ) + _ * 0 = 0
    rw [mul_zero, add_zero]
  have h₄ : joiningAction arcs mixedGauge mixedGauge ⟨Sum.inr (Sum.inl 0), α₁⟩
      ⟨Sum.inr (Sum.inr 0), β₂⟩ = -(β.1 pointOne ![] * α.1 pointZero ![]) := by
    have hu : pointOne ∈ range arcs.seam₁ := ⟨(0 : EuclideanSpace ℝ (Fin 0)), rfl⟩
    have hJ := effectiveAction_eq_seamIntegral arcs mixedGauge 0 ⟨Sum.inr (Sum.inl 0), α₁⟩
      (unitAt (range arcs.seam₁) pointOne)
    set J := seamPartner arcs mixedGauge 0 ⟨Sum.inr (Sum.inl 0), α₁⟩
    have hJ' : J.1 pointZero ![] = α₁.1 pointZero ![] := by
      have e₁ := (effectiveAction_arc (seamFieldB arcs (unitAt (range arcs.seam₁)
        pointOne)).2 α₁).symm.trans hJ
      have e₂ := integral_joined (s₁ := leftEnd) (s₂ := leftEnd)
        (fun _ ⟨_, h⟩ => Sum.inl_ne_inr h) (fun z => ⟨z, rfl⟩)
        (unitAt (range arcs.seam₁) pointOne).1 J.1
      have e := e₁.trans e₂
      rw [unitAt_self hu, one_mul] at e
      exact e.symm.trans ((congrArg (· * α₁.1 pointZero ![]) (unitAt_self hu)).trans
        (one_mul _))
    refine (Fintype.sum_unique (ι := Fin 1) _).trans ?_
    refine (congrArg ((-1 : ℝ) ^ (0 + 0 * 0) * ·) (effectiveAction_arc_swap β₂
      (seamFieldA arcs J).2)).trans ?_
    have hβ' : β.1 pointOne ![] = β₂.1 pointOne ![] :=
      (congrArg (fun η => η pointOne ![]) hβ).trans
        (congrArg (β₂.1 pointOne) (Subsingleton.elim _ ![]))
    have hα' : α.1 pointZero ![] = α₁.1 pointZero ![] :=
      (congrArg (fun η => η pointZero ![]) hα).trans
        (congrArg (α₁.1 pointZero) (Subsingleton.elim _ ![]))
    rw [hβ', hα', ← hJ', mul_zero, add_zero, pow_zero]
    exact one_mul _
  have hk : koszulSign ℝ (((0 : ℕ) : ℤ) - 1 - (0 : ℕ)) ((1 : ℤ) - (0 : ℕ)) = -1 := by
    simp [koszulSign]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁ h₂) h₃)
    (congrArg₂ (· * ·) hk h₄)).trans (by ring)

end FurtherNotions.GluedState
