/-
The value of the drawing of a foot with a turned leg.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.BentPlug
import Canon.Lemmas.FurtherNotions.KirbyValue.HookCurves
import Canon.Lemmas.FurtherNotions.KirbyValue.HookValue
import Canon.Lemmas.FurtherNotions.KirbyValue.ReadValue

/-!
# The value of a foot with a turned leg

The coupon of a foot of a 1-handle with two upper legs, one of which is turned round it, has the
value of the coupon with one lower and one upper leg.

## Main results

* `FurtherNotions.RelativeHandlebody.IsHookAngle.arrow_presentedVal`: the value of the drawing.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB.RibbonCat Kirby Kirby.KirbyTangleCat
open FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open scoped Real

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ}

/-- The maxima of a strand in both directions. -/
theorem evaluation_pairing_strands (s : Bool) :
    ((valuation (twistIso _) (KirbyPlug.strands 1 : KirbyFeet N)).pairing s).evaluation' ≍
      (incl capOne : (KirbyPlug.strands 1 ⊗ KirbyPlug.strands 1 : KirbyFeet N) ⟶ 𝟙_ _) := by
  cases s
  · exact heq_of_eq (KirbyValue.twistedPairing_evaluation_strand)
  · exact heq_of_eq (KirbyValue.evaluation_strand)

/-- The coupon of a foot with two upper legs, the left one bent down, is the coupon with one lower
and one upper leg. -/
theorem exists_hook_left (j : Fin N) (s n : Bool) :
    ∃ g : 𝟙_ (KirbyFeet N) ⟶ signedObj ((KirbyPlug.strands 1 : KirbyFeet N), s) ⊗
      signedObj ((KirbyPlug.strands 1 : KirbyFeet N), n), Arrow.mk g = Arrow.mk (plug j false 0 2) ∧
      Arrow.mk ((ρ_ (signedObj ((KirbyPlug.strands 1 : KirbyFeet N), !s))).inv ≫
        signedObj ((KirbyPlug.strands 1 : KirbyFeet N), !s) ◁ g ≫ (α_ _ _ _).inv ≫
          ((valuation (twistIso _) (KirbyPlug.strands 1 : KirbyFeet N)).pairing s).evaluation' ▷
            signedObj ((KirbyPlug.strands 1 : KirbyFeet N), n) ≫ (λ_ _).hom) =
        Arrow.mk (plug j false 1 1) := by
  have e := eq_of_heq (evaluation_pairing_strands (N := N) false)
  have e' := eq_of_heq (evaluation_pairing_strands (N := N) true)
  cases s <;> cases n <;> refine ⟨plug j false 0 2, rfl, ?_⟩ <;> first | rw [e] | rw [e']
  all_goals exact congrArg Arrow.mk ((congrArg (· ≫ _) (KirbyValue.rightUnitor_inv_eq _)).trans
    ((Category.id_comp _).trans (plug_false_succ j 0 1).symm))

/-- The coupon of a foot with two upper legs, the right one bent down, is the coupon with one lower
and one upper leg. -/
theorem exists_hook_right (j : Fin N) (s n : Bool) :
    ∃ g : 𝟙_ (KirbyFeet N) ⟶ signedObj ((KirbyPlug.strands 1 : KirbyFeet N), n) ⊗
      signedObj ((KirbyPlug.strands 1 : KirbyFeet N), !s), Arrow.mk g = Arrow.mk (plug j true 0 2) ∧
      Arrow.mk ((λ_ (signedObj ((KirbyPlug.strands 1 : KirbyFeet N), s))).inv ≫
        g ▷ signedObj ((KirbyPlug.strands 1 : KirbyFeet N), s) ≫ (α_ _ _ _).hom ≫
          signedObj ((KirbyPlug.strands 1 : KirbyFeet N), n) ◁
            ((valuation (twistIso _) (KirbyPlug.strands 1 : KirbyFeet N)).pairing s).evaluation' ≫
              (ρ_ _).hom) = Arrow.mk (plug j true 1 1) := by
  have e := eq_of_heq (evaluation_pairing_strands (N := N) false)
  have e' := eq_of_heq (evaluation_pairing_strands (N := N) true)
  have h : (λ_ (KirbyPlug.strands 1 : KirbyFeet N)).inv =
      𝟙 (KirbyPlug.strands 1 : KirbyFeet N) := by
    obtain ⟨h, e⟩ := IsStrict.exists_leftUnitor_eq (KirbyPlug.strands 1 : KirbyFeet N)
    rw [e]
    rfl
  cases s <;> cases n <;> refine ⟨plug j true 0 2, rfl, ?_⟩ <;> first | rw [e] | rw [e']
  all_goals exact congrArg Arrow.mk ((congrArg (· ≫ _) h).trans
    ((Category.id_comp _).trans (plug_true_succ j 0 1).symm))

variable {β : ℝ → ℝ} {μ : ℝ} {d : Fin 2 → Bool} {A B : Boundary (KirbyFeet N)}
  {col : (crownGraph d).Colouring (KirbyFeet N)}

/-- The turned leg is bent, the other one rises. -/
theorem IsHookAngle.isBent (h : IsHookAngle β μ) {e : Bool}
    (hP : (hookCurves β e d).IsGood col A B) : KirbyValue.IsBent (hookCurves β e d)
      (turnedRibbon e) (turnedRibbon !e) (100 / 41 * (μ - 1)) where
  ne := (ne_turnedRibbon_iff.2 rfl).symm
  mem := ⟨by linarith [h.mem.1], by linarith [h.mem.2]⟩
  rises s hs := (h.deriv_axis_pos d (ne_turnedRibbon_iff.2 rfl) hs.1).trans_eq
    (hP.deriv_height _ s).symm
  turns s hs hne := (h.deriv_hook_pos e d hs.1 hne).trans_eq
    (congrArg (_ * ·) (hP.deriv_height _ s).symm)
  nondegenerate := h.iteratedDeriv_hook_neg e d

/-- **The coupon of a foot with a leg turned round it** has the value of the coupon with one lower
and one upper leg. -/
theorem IsHookAngle.arrow_presentedVal (h : IsHookAngle β μ) (j : Fin N) (e : Bool)
    (hcol : ∀ i : Fin 2, col.ribbon i = KirbyPlug.strands 1)
    (hc : Arrow.mk (col.coupon (0 : Fin 1)) = Arrow.mk (plug j e 0 2)) (hA : A.IsCentred)
    (hB : B.IsCentred) (hP : (hookCurves β e d).IsGood col A B) {D : Diagram A B}
    (hD : D.shape = (hookCurves β e d).shape col) :
    Arrow.mk (D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB) =
      Arrow.mk (plug j e 1 1) := by
  cases e
  · obtain ⟨g, hg, hv⟩ := exists_hook_left j (d 0) (d 1)
    refine (KirbyValue.arrow_presentedVal_of_isBent_left
      (a := fun _ x => 1 / 2 + 50 / 141 * Real.sin ((2 * x - 1) * (π / 4))) _ hA hB hP
      (fun _ _ => rfl) hD (h.isBent hP) (fun s hs e => ?_) (hcol 0) (hcol 1) g
      (hg.trans hc.symm)).trans hv
    have h1 := h.lt_curve false d hs.1 e
    have h2 : (2 * 0 - 1) * (π / 4) = -(π / 4) := by ring
    simp only [outward, Bool.false_eq_true, if_false, h2, Real.sin_neg] at h1 ⊢
    exact (by linarith : ((hookCurves β false d).curve (turnedRibbon false) s).1 <
      1 / 2 + 50 / 141 * -Real.sin (π / 4))
  · obtain ⟨g, hg, hv⟩ := exists_hook_right j (!d 1) (d 0)
    refine (KirbyValue.arrow_presentedVal_of_isBent_right
      (a := fun _ x => 1 / 2 + 50 / 141 * Real.sin ((2 * x - 1) * (π / 4))) _ hA hB hP
      (fun _ _ => rfl) hD (h.isBent hP) (fun s hs e => ?_) (hcol 1) (hcol 0) g
      (hg.trans hc.symm)).trans hv
    have h1 := h.lt_curve true d hs.1 e
    have h2 : (2 * 1 - 1) * (π / 4) = π / 4 := by ring
    simp only [outward, if_true, h2] at h1 ⊢
    exact (by linarith : 1 / 2 + 50 / 141 * Real.sin (π / 4) <
      ((hookCurves β true d).curve (turnedRibbon true) s).1)

end FurtherNotions.RelativeHandlebody

end
