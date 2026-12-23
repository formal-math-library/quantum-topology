/-
The laws of the loops of a module category over the annulus, for the right action.
-/
import Canon.Lemmas.Supplements.AnnulusTensor.RightLoops

/-!
# Loops round a puncture

Let a braided category `A` act on `M` from the right, with automorphisms `Γ m a` of `m ⊙ᵣ a` whose
inverses make `M` a left module category over the annulus.  Then `Γ` obeys the laws of a disc that
loops round a puncture.  This is the converse of `Supplements.isAnnulusModule_symm`.

## Main results

* `FurtherNotions.AnnulusCategory.loop_naturality`, `FurtherNotions.AnnulusCategory.loop_act` and
  `FurtherNotions.AnnulusCategory.loop_tensor`: the laws.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction
open FactorizationHomology.Bridge (leftActionOfRight)
open Supplements (IsAnnulusModule)

namespace FurtherNotions.AnnulusCategory

variable {A M : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [Category* M]
  [MonoidalRightAction A M] {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}

attribute [local instance] leftActionOfRight

variable (h : IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm)

include h

/-- The loops are natural. -/
theorem loop_naturality {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a') :
    (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g) := by
  have e : (f ⊙ᵣₘ g) ≫ (Γ m' a').inv = (Γ m a).inv ≫ (f ⊙ᵣₘ g) := h.naturality g f
  rw [← cancel_mono (Γ m' a').inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
    e, Iso.hom_inv_id_assoc]

/-- The loop of a disc beside another one is the outer loop between inverse braidings. -/
theorem loop_act (m : M) (a b : A) : (Γ (m ⊙ᵣ a) b).hom =
    (αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv ≫ (αᵣ m b a).hom ≫ (Γ m b).hom ⊵ᵣ a ≫
      (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom := by
  have e : (Γ m b).inv ⊵ᵣ a = ((αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv) ≫ m ⊴ᵣ (β_ b a).inv ≫
      (m ⊴ᵣ (β_ b a).hom ≫ (αᵣ m a b).hom) ≫ (Γ (m ⊙ᵣ a) b).inv ≫
      ((αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv) ≫ m ⊴ᵣ (β_ a b).inv ≫
      m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom := h.id_tensor a b m
  have e₂ : (Γ (m ⊙ᵣ a) b).inv = (αᵣ m a b).inv ≫ m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom ≫
      (Γ m b).inv ⊵ᵣ a ≫ (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ b a).hom ≫ (αᵣ m a b).hom := by
    rw [e]
    simp
  rw [← cancel_epi (Γ (m ⊙ᵣ a) b).inv, Iso.inv_hom_id, e₂]
  simp

/-- The loop of two discs is made of their loops and the inverse double braiding. -/
theorem loop_tensor (m : M) (a b : A) : (Γ m (a ⊗ b)).hom =
    m ⊴ᵣ (β_ b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom ≫ (Γ (m ⊙ᵣ a) b).hom ≫
      (Γ m a).hom ⊵ᵣ b ≫ (αᵣ m a b).inv := by
  have e : (Γ m (b ⊗ a)).inv = m ⊴ᵣ (β_ b a).hom ≫ m ⊴ᵣ (β_ a b).hom ≫
      (m ⊴ᵣ (β_ b a).hom ≫ (αᵣ m a b).hom) ≫ (Γ m a).inv ⊵ᵣ b ≫ (Γ (m ⊙ᵣ a) b).inv ≫
      (αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv := h.tensor b a m
  have hn := loop_naturality h (𝟙 m) ((β_ b a).hom ≫ (β_ a b).hom ≫ (β_ b a).hom)
  have e₂ : (Γ m (b ⊗ a)).hom ≫ m ⊴ᵣ (β_ b a).hom ≫ m ⊴ᵣ (β_ a b).hom ≫ m ⊴ᵣ (β_ b a).hom =
      m ⊴ᵣ (β_ b a).hom ≫ (αᵣ m a b).hom ≫ (Γ (m ⊙ᵣ a) b).hom ≫ (Γ m a).hom ⊵ᵣ b ≫
        (αᵣ m a b).inv := by
    rw [← cancel_epi (Γ m (b ⊗ a)).inv, Iso.inv_hom_id_assoc, e]
    simp
  simp only [id_actionHom, actionHomRight_comp, Category.assoc, e₂] at hn
  rw [← cancel_epi (m ⊴ᵣ (β_ b a).hom ≫ m ⊴ᵣ (β_ a b).hom ≫ m ⊴ᵣ (β_ b a).hom)]
  simp only [Category.assoc]
  rw [hn]
  simp

end FurtherNotions.AnnulusCategory
