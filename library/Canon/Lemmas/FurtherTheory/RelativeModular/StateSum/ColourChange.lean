/-
The ends of an edge under a change of colour and direction.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.GluedMaps
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.TrivalentInvariance

/-!
# Changing the colour and the direction of an edge

An isomorphism of the colour, or of its dual when the direction turns round, gives isomorphisms of
the objects at the two ends of an edge that respect both evaluations.

## Main results

* `SpineCalculus.colourEndIso`: the isomorphisms of the ends for a new colour.
* `SpineCalculus.directedEndIso`: the isomorphisms for a new colour and direction.
* `SpineCalculus.changedEndIso_comp_evaluation`: they respect the evaluations.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe v u

namespace SpineCalculus

open PivotalCategoryB TetrahedralLabelling TuraevViro

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The ends of an edge with a new colour and the old direction. -/
def colourEndIso {x y : C} (w : x ≅ y) : ∀ s : Bool, signedEnd id (x, s) ≅ signedEnd id (y, s)
  | true => w
  | false => ⟨rightAdjointMate w.inv, rightAdjointMate w.hom,
      show rightAdjointMate w.inv ≫ rightAdjointMate w.hom = 𝟙 (xᘁ : C) by
        rw [← comp_rightAdjointMate, w.hom_inv_id, rightAdjointMate_id],
      show rightAdjointMate w.hom ≫ rightAdjointMate w.inv = 𝟙 (yᘁ : C) by
        rw [← comp_rightAdjointMate, w.inv_hom_id, rightAdjointMate_id]⟩

/-- They respect both evaluations. -/
theorem colourEndIso_comp_evaluation {x y : C} (w : x ≅ y) (s : Bool)
    (h : (x, s) = (((x, !s) : C × Bool).1, !((x, !s) : C × Bool).2))
    (h' : (y, s) = (((y, !s) : C × Bool).1, !((y, !s) : C × Bool).2)) :
    ((colourEndIso w s).hom ⊗ₘ (colourEndIso w (!s)).hom) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id (y, !s)) (signedEnd id (y, s))
          (endPairing h') =
      @ExactPairing.evaluation _ _ _ (signedEnd id (x, !s)) (signedEnd id (x, s))
          (endPairing h) := by
  cases s
  · change (rightAdjointMate w.inv ⊗ₘ w.hom) ≫ ε_ y (yᘁ : C) = ε_ x (xᘁ : C)
    rw [MonoidalCategory.tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, w.hom_inv_id, whiskerLeft_id, Category.id_comp]
  · change (w.hom ⊗ₘ rightAdjointMate w.inv) ≫ (pivotalIso y).hom ▷ (yᘁ : C) ≫
        ε_ (yᘁ : C) ((yᘁ : C)ᘁ : C) = (pivotalIso x).hom ▷ (xᘁ : C) ≫ ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C)
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc,
      pivotalIso_naturality, comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation,
      whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_rightAdjointMate,
      w.hom_inv_id, rightAdjointMate_id, whiskerLeft_id, Category.id_comp]

/-- The colour of an edge seen in a direction that is turned round when `r` holds. -/
abbrev directedColour (r : Bool) (x : C) : C :=
  bif r then (xᘁ : C) else x

/-- A direction turned round when `r` holds. -/
abbrev directedSide (r s : Bool) : Bool :=
  bif r then !s else s

/-- The ends of an edge with a new colour and a new direction. -/
def directedEndIso {x y : C} : ∀ (r : Bool), (directedColour r x ≅ y) → ∀ s : Bool,
    signedEnd id (x, s) ≅ signedEnd id (y, directedSide r s)
  | false, w, s => colourEndIso w s
  | true, w, s => reverseIfIso true (x, s) ≪≫ colourEndIso w (!s)

/-- They respect both evaluations. -/
theorem directedEndIso_comp_evaluation {x y : C} (r : Bool) (w : directedColour r x ≅ y) (s : Bool)
    (h : (x, s) = (((x, !s) : C × Bool).1, !((x, !s) : C × Bool).2))
    (h' : (y, directedSide r s) =
      (((y, directedSide r !s) : C × Bool).1, !((y, directedSide r !s) : C × Bool).2)) :
    ((directedEndIso r w s).hom ⊗ₘ (directedEndIso r w (!s)).hom) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id (y, directedSide r !s))
          (signedEnd id (y, directedSide r s)) (endPairing h') =
      @ExactPairing.evaluation _ _ _ (signedEnd id (x, !s)) (signedEnd id (x, s))
          (endPairing h) := by
  cases r
  · exact colourEndIso_comp_evaluation w s h h'
  · change (((reverseIfIso true (x, s)).hom ≫ (colourEndIso w (!s)).hom) ⊗ₘ
      ((reverseIfIso true (x, !s)).hom ≫ (colourEndIso w (!!s)).hom)) ≫ _ = _
    have h'' : ((xᘁ : C), !s) = ((((xᘁ : C), !!s) : C × Bool).1, !(((xᘁ : C), !!s) : C × Bool).2) :=
      by simp
    refine (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _).symm).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (reverseIfIso_comp_evaluation
      (r := true) (r' := true) (e := (x, s))
      (e' := (x, !s)) rfl h h''))
    exact congrArg (_ ≫ ·) (colourEndIso_comp_evaluation w (!s) h'' h')

/-- The isomorphisms respect the evaluations wherever the two ends of an edge are read. -/
theorem changedEndIso_comp_evaluation {ι : Type*} {c c' : ι → C} {r : ι → Bool}
    (w : ∀ i, directedColour (r i) (c i) ≅ c' i) {i j : ι} (hij : j = i) {s s' : Bool}
    (hs : s' = !s) {q q' : C × Bool} (hq : (c' i, directedSide (r i) s) = q)
    (hq' : (c' j, directedSide (r j) s') = q') (h : (c i, s) = (c j, !s'))
    (h' : q = (q'.1, !q'.2)) :
    ((directedEndIso (r i) (w i) s ≪≫ eqToIso (congrArg (signedEnd id) hq)).hom ⊗ₘ
        (directedEndIso (r j) (w j) s' ≪≫ eqToIso (congrArg (signedEnd id) hq')).hom) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id q') (signedEnd id q) (endPairing h') =
      @ExactPairing.evaluation _ _ _ (signedEnd id (c j, s')) (signedEnd id (c i, s))
          (endPairing h) := by
  subst hij hs hq hq'
  simp only [eqToIso_refl, Iso.trans_refl]
  exact directedEndIso_comp_evaluation _ _ s h h'

/-- The isomorphisms agree wherever an end is read. -/
theorem changedEndIso_eq {ι : Type*} {c c' : ι → C} {r : ι → Bool}
    (w : ∀ i, directedColour (r i) (c i) ≅ c' i) {i j : ι} (hij : j = i) {s s' : Bool}
    (hs : s' = s) {q q' : C × Bool} (hq : (c' i, directedSide (r i) s) = q)
    (hq' : (c' j, directedSide (r j) s') = q') (h : (c j, s') = (c i, s)) (h' : q = q') :
    (directedEndIso (r j) (w j) s' ≪≫ eqToIso (congrArg (signedEnd id) hq')).hom =
      eqToHom (congrArg (signedEnd id) h) ≫
        (directedEndIso (r i) (w i) s ≪≫ eqToIso (congrArg (signedEnd id) hq)).hom ≫
          eqToHom (congrArg (signedEnd id) h') := by
  subst hij hs hq hq'
  simp

end SpineCalculus
