/-
The class of a normal form is determined by its Kirby tangle.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Interpretation
import Canon.Lemmas.FurtherNotions.KirbyHandles.Soundness
import Canon.Lemmas.FurtherNotions.KirbyLocal.Presentation

/-!
# Normal forms from Kirby tangles

A Kirby tangle determines the normal forms of its diagrams up to moves of the handles.  For the
Kirby tangle of a normal form these are the moves of that normal form.

## Main definitions

* `FurtherNotions.KirbyHandles.Handled.ofKirby`: the functor from Kirby tangles to undotted tangles with
  standing handles.

## Main results

* `FurtherNotions.KirbyHandles.Handled.ofKirby_formHom`: the class of a form is recovered from its Kirby
  tangle.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PROB (Presented Word Congr)

namespace FurtherNotions.KirbyHandles.Handled

open AdjoinedStates Undotted NormalForm Extended KirbyLocal Kirby

/-- The normal form of a Kirby tangle. -/
def ofKirby : KirbyTangleCat ⥤ Handled where
  obj A := ends A.ends
  map := Quotient.lift (fun f => interp (word f)) fun _ _ h => interp_congr (twoDeformation_iff.1 h)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

/-- The normal form of a Kirby tangle with strands on its left is the normal form of the tangle with
the same strands on its left. -/
theorem ofKirby_whiskerLeft (Z : KirbyTangleCat) {A B : KirbyTangleCat} (f : A ⟶ B) :
    ofKirby.map (Z ◁ f) = ofKirby.obj Z ◁ ofKirby.map f :=
  Quotient.inductionOn f fun _ => id_tensorHom _ _

/-- The diagram of an undotted tangle has this tangle as its normal form. -/
theorem interp_diagram {a b : ℕ} (f : Word Turn a b) :
    interp (word (Undotted.diagram f)) = plain (Presented.homMk f) := by
  induction f with
  | op p => cases p <;> rfl
  | id a => rfl
  | comp f g hf hg => exact congrArg₂ (· ≫ ·) hf hg
  | tensor f g hf hg => exact (congrArg₂ (· ⊗ₘ ·) hf hg).trans (plain_tensorHom _ _)
  | braid a b => rfl
  | braidInv a b => rfl

/-- An undotted tangle is recovered from its Kirby tangle. -/
theorem ofKirby_toKirby {A B : Undotted} (f : A ⟶ B) : ofKirby.map (toKirby.map f) = plain f :=
  Quotient.inductionOn f interp_diagram

/-- The normal form of a dotted unknot around a bundle is the dotted unknot of a standing handle. -/
theorem ofKirby_ringAt (n : ℕ) :
    ofKirby.map (KirbyTangleCat.ringAt (KirbyTangleCat.mk n)) = ring (ends n) := by
  change interp (word (KirbyDiagram.ring n)) = _
  simp only [word, interp]

/-- The normal form of the Kirby tangle of a standing handle is the standing handle. -/
theorem ofKirby_standing (n : ℕ) :
    ofKirby.map (standing (KirbyTangleCat.mk n)) = foot (ends n) := by
  refine (ofKirby.map_comp _ _).trans (Eq.trans ?_ (Feet.coevaluation_ringOf (foot (ends n))))
  exact congrArg₂ (· ≫ ·) (interp_nestedCup n)
    ((ofKirby_whiskerLeft _ _).trans (congrArg (ends n ◁ ·) (ofKirby_ringAt n)))

/-- The class of a form is recovered from its Kirby tangle. -/
theorem ofKirby_formHom {A B : Undotted} (x : Form legs A B) :
    ofKirby.map (formHom x) = homMk x := by
  induction x using Form.induction with
  | id => exact (congrArg ofKirby.map (formHom_ofHom (𝟙 A))).trans (ofKirby_toKirby (𝟙 A))
  | @state B x n ih =>
    rw [← attach_feet, homMk_attach, ← ih, attach_feet, formHom_state]
    have h : ofKirby.map ((ρ_ (toKirby.obj B)).inv ≫
        toKirby.obj B ◁ standing (KirbyTangleCat.mk n)) =
          (ρ_ (.mk B : Handled)).inv ≫ (.mk B : Handled) ◁ foot (ends n) :=
      (ofKirby.map_comp _ _).trans (congrArg₂ (· ≫ ·) rfl
        ((ofKirby_whiskerLeft _ _).trans (congrArg _ (ofKirby_standing n))))
    exact (ofKirby.map_comp _ _).trans (congrArg (ofKirby.map (formHom x) ≫ ·) h)
  | post x f ih =>
    rw [formHom_post, homMk_post, ← ih, ← ofKirby_toKirby]
    exact ofKirby.map_comp _ _

end FurtherNotions.KirbyHandles.Handled
