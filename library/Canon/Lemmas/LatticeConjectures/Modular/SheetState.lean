/-
The word of one sheet while an end runs through a visit.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The state of one sheet during a visit

While an end runs in one sheet, the word of the sheet has the cups of the chords that are done
and the pair of the end with the point at which it came into the sheet; the end stands between the
root side and the rest of the word.  The other point was put in its place by a crossing past what
lies before it.  The end leaves the sheet by going to its place in the same way.

## Main definitions

* `LatticeConjectures.Modular.pushPast`: a point put in the second part of a word.
* `LatticeConjectures.Modular.pushInto`: a point put in the first part of a word.
* `LatticeConjectures.Modular.openState`: the word of a sheet with an end.

## Main results

* `closedState_comp_open`: an end comes into a sheet.
* `openState_comp_push`, `openState_comp_pushInto`: it leaves the sheet.
-/

open CategoryTheory MonoidalCategory

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {Z Y W W₁ W₂ R R' V V' : C}

/-- A point passes the first part of a word and is put in the second. -/
def pushPast (a : W ≅ R ⊗ V) (h : Y ⊗ V ⟶ V') (b : W₁ ≅ R ⊗ V') : Y ⊗ W ⟶ W₁ :=
  Y ◁ a.hom ≫ (α_ Y R V).inv ≫ (β_ Y R).hom ▷ V ≫ (α_ R Y V).hom ≫ R ◁ h ≫ b.inv

/-- A point is put in the first part of a word. -/
def pushInto (a : W ≅ R ⊗ V) (h : Y ⊗ R ⟶ R') (b : W₁ ≅ R' ⊗ V) : Y ⊗ W ⟶ W₁ :=
  Y ◁ a.hom ≫ (α_ Y R V).inv ≫ h ▷ V ≫ b.inv

/-- The word of a sheet with an end `Z`, its partner put in place by `h`: the end stands between
the two parts of the word. -/
def openState (η : 𝟙_ C ⟶ Z ⊗ Y) (f : 𝟙_ C ⟶ W) (h : Y ⊗ W ⟶ W₁) (a : W₁ ≅ R ⊗ V) :
    𝟙_ C ⟶ R ⊗ (Z ⊗ V) :=
  (λ_ _).inv ≫ (η ⊗ₘ f) ≫ (α_ Z Y W).hom ≫ Z ◁ h ≫ Z ◁ a.hom ≫ (α_ Z R V).inv ≫
    (β_ Z R).hom ▷ V ≫ (α_ R Z V).hom

/-- An end comes into a sheet: a pair is created at the place of the end and the other point goes
on past what stands before it. -/
theorem closedState_comp_open (η : 𝟙_ C ⟶ Z ⊗ Y) (f : 𝟙_ C ⟶ W) (a : W ≅ R ⊗ V)
    (h : Y ⊗ V ⟶ V') (b : W₁ ≅ R ⊗ V') :
    (f ≫ a.hom ≫ R ◁ (λ_ V).inv) ≫ R ◁ (η ▷ V ≫ (α_ Z Y V).hom ≫ Z ◁ h) =
      openState η f (pushPast a h b) b := by
  have slide : (λ_ R).inv ≫ η ▷ R ≫ (α_ Z Y R).hom ≫ Z ◁ (β_ Y R).hom ≫ (α_ Z R Y).inv ≫
      (β_ Z R).hom ▷ Y ≫ (α_ R Z Y).hom = (ρ_ R).inv ≫ R ◁ η := by
    have h := BraidedCategory.braiding_naturality_left η R
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    simp only [Category.assoc] at h
    rw [h]
    simp
  rw [openState, pushPast]
  symm
  calc
    _ = (f ≫ a.hom) ⊗≫ ((λ_ R).inv ≫ η ▷ R ≫ (α_ Z Y R).hom ≫ Z ◁ (β_ Y R).hom ≫
        (α_ Z R Y).inv) ▷ V ⊗≫ ((Z ⊗ R) ◁ h ≫ (β_ Z R).hom ▷ V') ⊗≫ 𝟙 _ := by
      rw [← whiskerLeft_comp_assoc Z _ b.hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, tensorHom_def']
      calc
        _ = 𝟙 _ ⊗≫ f ⊗≫ (η ▷ W ≫ (Z ⊗ Y) ◁ a.hom) ⊗≫ Z ◁ (β_ Y R).hom ▷ V ⊗≫
            Z ◁ R ◁ h ⊗≫ (β_ Z R).hom ▷ V' ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = (f ≫ a.hom) ⊗≫ ((λ_ R).inv ≫ η ▷ R ≫ (α_ Z Y R).hom ≫ Z ◁ (β_ Y R).hom ≫
        (α_ Z R Y).inv ≫ (β_ Z R).hom ▷ Y ≫ (α_ R Z Y).hom) ▷ V ⊗≫ R ◁ Z ◁ h ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [slide]; monoidal

/-- The end leaves the sheet for a place in the second part. -/
theorem openState_comp_push (η : 𝟙_ C ⟶ Z ⊗ Y) (f : 𝟙_ C ⟶ W) (h : Y ⊗ W ⟶ W₁)
    (a : W₁ ≅ R ⊗ V) (h' : Z ⊗ V ⟶ V') (b : W₂ ≅ R ⊗ V') :
    openState η f h a ≫ R ◁ h' =
      ((λ_ _).inv ≫ (η ⊗ₘ f) ≫ (α_ Z Y W).hom ≫ Z ◁ h ≫ pushPast a h' b) ≫ b.hom := by
  simp [openState, pushPast]

/-- The end leaves the sheet for a place in the first part. -/
theorem openState_comp_pushInto (η : 𝟙_ C ⟶ Z ⊗ Y) (f : 𝟙_ C ⟶ W) (h : Y ⊗ W ⟶ W₁)
    (a : W₁ ≅ R ⊗ V) (h' : Z ⊗ R ⟶ R') (b : W₂ ≅ R' ⊗ V) :
    openState η f h a ≫ (α_ R Z V).inv ≫ ((β_ Z R).inv ≫ h') ▷ V =
      ((λ_ _).inv ≫ (η ⊗ₘ f) ≫ (α_ Z Y W).hom ≫ Z ◁ h ≫ pushInto a h' b) ≫ b.hom := by
  simp [openState, pushInto]

end LatticeConjectures.Modular
