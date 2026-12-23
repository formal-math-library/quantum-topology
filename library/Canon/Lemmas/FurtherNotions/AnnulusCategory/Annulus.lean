/-
The category of the annulus: free modules over the coend algebra, with the loop of a disc.
-/
import Canon.Lemmas.FurtherNotions.AnnulusCategory.CentralAction
import Canon.Lemmas.FurtherNotions.AnnulusCategory.CoendCentral

/-!
# The discs of the annulus

For a braided category `A` with coend algebra `F`, the category of the annulus is that of the
`F`-modules, and the discs in it are the free ones.  They form a monoidal category, as `F` is a
commutative algebra of the Drinfeld centre.  A disc that goes once round the annulus is an
endomorphism, the loop.

## Main definitions

* `FurtherNotions.AnnulusCategory.Annulus F`: the free modules over the coend algebra.
* `FurtherNotions.AnnulusCategory.loop F V`: the loop of the dual of `V`.

## Main results

* `FurtherNotions.AnnulusCategory.inc_ι_comp_unitMap`: the identification of `F` with the internal
  endomorphisms of the unit is the moment map of the loop.
* `FurtherNotions.AnnulusCategory.unitMap_actionHomLeft`: so in every module category over the annulus
  the map from `F` to the internal endomorphisms of an object is made of its loop.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open TensorCat TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj

universe v v' u u'

noncomputable section

namespace FurtherNotions.AnnulusCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- A pair of strands that is closed by a map to the unit passes an object. -/
theorem pair_pass {V X : A} (e : V ⊗ X ⟶ 𝟙_ A) (Y : A) :
    V ◁ (β_ X Y).inv ≫ (α_ V X Y).inv ≫ e ▷ Y = (α_ V Y X).inv ≫ (β_ V Y).hom ▷ X ≫
      (α_ Y V X).hom ≫ Y ◁ e ≫ (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have h := braiding_naturality_left e Y
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  rw [← cancel_epi (V ◁ (β_ X Y).hom), ← cancel_epi (α_ V X Y).hom]
  simp only [Category.assoc] at h
  rw [← reassoc_of% h]
  simp

/-- A strand that passes a pair, and is closed with its second strand, is straight. -/
theorem pair_straighten (V : A) [HasRightDual V] :
    (β_ V (Vᘁ : A)).inv ≫ V ◁ ((ρ_ (Vᘁ : A)).inv ≫ (Vᘁ : A) ◁ η_ V (Vᘁ : A) ≫
      (α_ (Vᘁ : A) V (Vᘁ : A)).inv) ≫ (α_ V ((Vᘁ : A) ⊗ V) (Vᘁ : A)).inv ≫
        (β_ V ((Vᘁ : A) ⊗ V)).hom ▷ (Vᘁ : A) ≫ (α_ ((Vᘁ : A) ⊗ V) V (Vᘁ : A)).hom ≫
          ((Vᘁ : A) ⊗ V) ◁ ((β_ V (Vᘁ : A)).hom ≫ ε_ V (Vᘁ : A)) ≫ (ρ_ _).hom = 𝟙 _ := by
  let X : A := (Vᘁ : A)
  have h := braiding_naturality_right V (η_ V X)
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  calc _ = 𝟙 _ ⊗≫ (β_ V X).inv ⊗≫ ((V ⊗ X) ◁ η_ V X ≫ (β_ V X).hom ▷ (V ⊗ X)) ⊗≫
        X ◁ ((β_ V V).hom ▷ X ⊗≫ V ◁ (β_ V X).hom) ⊗≫ (X ⊗ V) ◁ ε_ V X ⊗≫ 𝟙 _ := by
        rw [braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ V X).inv ≫ (β_ V X).hom) ⊗≫ X ◁ (V ◁ η_ V X ≫ (α_ V V X).inv ≫
        (β_ V V).hom ▷ X ≫ (α_ V V X).hom ≫ V ◁ (β_ V X).hom ≫ (α_ V X V).inv) ⊗≫
          (X ⊗ V) ◁ ε_ V X ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ V X ▷ V ≫ (α_ V X V).hom ≫ V ◁ ε_ V X) ⊗≫ 𝟙 _ := by
        rw [h, Iso.inv_hom_id]
        monoidal
    _ = 𝟙 _ := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal

variable [∀ X : A, (tensorLeft X).IsLeftAdjoint] (F : CoendAlgebra A)

/-- The discs of the annulus: the free modules over the coend algebra. -/
abbrev Annulus : Type u :=
  FreeMod ((forget A).obj (central F))

/-- The loop: the disc `V*` goes once round the annulus. -/
def loop (V : A) [HasRightDual V] : (FreeMod.of (Vᘁ : A) : Annulus F) ⟶ FreeMod.of (Vᘁ : A) :=
  ⟨(ρ_ (Vᘁ : A)).inv ≫ (Vᘁ : A) ◁ η_ V (Vᘁ : A) ≫ (α_ (Vᘁ : A) V (Vᘁ : A)).inv ≫
    F.ι V ▷ (Vᘁ : A) ≫ (β_ (Vᘁ : A) F.X).inv⟩

/-- On `V* ⊗ V` the identification of the coend algebra with the internal endomorphisms of the unit
is the loop of `V*` beside `V`, followed by the evaluation: it is the moment map of the unit. -/
theorem inc_ι_comp_unitMap (V : A) [HasRightDual V] :
    (FreeMod.inc (F.ι V) : (FreeMod.of ((Vᘁ : A) ⊗ V) : Annulus F) ⟶ FreeMod.of F.X) ≫
        unitMap (central F) =
      FreeMod.inc (β_ V (Vᘁ : A)).inv ≫ (FreeMod.of V : Annulus F) ◁ loop F V ≫
        FreeMod.inc ((β_ V (Vᘁ : A)).hom ≫ ε_ V (Vᘁ : A)) := by
  let X : A := (Vᘁ : A)
  have key : F.ι V ≫ (λ_ F.X).inv = (β_ V X).inv ≫ (V ◁ ((ρ_ X).inv ≫ X ◁ η_ V X ≫
      (α_ X V X).inv ≫ F.ι V ▷ X ≫ (β_ X F.X).inv) ≫ (α_ V X F.X).inv) ≫
        ((β_ V X).hom ≫ ε_ V X) ▷ F.X := by
    have hs := pair_straighten V
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hs ⊢
    rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (β_ V X).hom] at hs
    rw [pair_pass, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, rightUnitor_naturality_assoc, reassoc_of% hs]
  let l : (FreeMod.of V : Annulus F) ⊗ FreeMod.of X ⟶ FreeMod.of V ⊗ FreeMod.of X :=
    (FreeMod.of V : Annulus F) ◁ loop F V
  let a : (FreeMod.of (X ⊗ V) : Annulus F) ⟶ FreeMod.of (V ⊗ X) := FreeMod.inc (β_ V X).inv
  let b : (FreeMod.of (V ⊗ X) : Annulus F) ⟶ FreeMod.of (𝟙_ A) :=
    FreeMod.inc ((β_ V X).hom ≫ ε_ V X)
  have h₁ : FreeMod.Hom.hom ((FreeMod.inc (F.ι V) : (FreeMod.of (X ⊗ V) : Annulus F) ⟶
      FreeMod.of F.X) ≫ unitMap (central F)) = F.ι V ≫ (λ_ F.X).inv :=
    FreeMod.inc_comp_hom (F.ι V) (unitMap (central F))
  have h₂ : FreeMod.Hom.hom (a ≫ l ≫ b) = (β_ V X).inv ≫ FreeMod.Hom.hom (l ≫ b) :=
    FreeMod.inc_comp_hom (β_ V X).inv (l ≫ b)
  have h₃ : FreeMod.Hom.hom (l ≫ b) = FreeMod.Hom.hom l ≫ ((β_ V X).hom ≫ ε_ V X) ▷ F.X :=
    FreeMod.comp_inc_hom l ((β_ V X).hom ≫ ε_ V X)
  exact FreeMod.hom_ext (h₁.trans (key.trans (h₂.trans (congrArg (_ ≫ ·) h₃)).symm))

open scoped MonoidalLeftAction in
/-- In a module category over the annulus the map from the coend algebra to the internal
endomorphisms of an object is on `V* ⊗ V` the loop of `V*`, beside `V`, followed by the
evaluation. -/
theorem unitMap_actionHomLeft {M : Type u'} [Category.{v'} M] [MonoidalLeftAction (Annulus F) M]
    (N : M) (V : A) [HasRightDual V] :
    (FreeMod.inc (F.ι V) : (FreeMod.of ((Vᘁ : A) ⊗ V) : Annulus F) ⟶ FreeMod.of F.X) ⊵ₗ N ≫
        unitMap (central F) ⊵ₗ N =
      (FreeMod.inc (β_ V (Vᘁ : A)).inv : (FreeMod.of ((Vᘁ : A) ⊗ V) : Annulus F) ⟶
          FreeMod.of V ⊗ FreeMod.of (Vᘁ : A)) ⊵ₗ N ≫
        (αₗ (FreeMod.of V : Annulus F) (FreeMod.of (Vᘁ : A)) N).hom ≫
          (FreeMod.of V : Annulus F) ⊴ₗ loop F V ⊵ₗ N ≫
            (αₗ (FreeMod.of V : Annulus F) (FreeMod.of (Vᘁ : A)) N).inv ≫
              (FreeMod.inc ((β_ V (Vᘁ : A)).hom ≫ ε_ V (Vᘁ : A)) :
                (FreeMod.of V ⊗ FreeMod.of (Vᘁ : A) : Annulus F) ⟶ 𝟙_ (Annulus F)) ⊵ₗ N := by
  let l : (FreeMod.of V : Annulus F) ⊗ FreeMod.of (Vᘁ : A) ⟶ FreeMod.of V ⊗ FreeMod.of (Vᘁ : A) :=
    (FreeMod.of V : Annulus F) ◁ loop F V
  let a : (FreeMod.of ((Vᘁ : A) ⊗ V) : Annulus F) ⟶ FreeMod.of V ⊗ FreeMod.of (Vᘁ : A) :=
    FreeMod.inc (β_ V (Vᘁ : A)).inv
  let b : (FreeMod.of V : Annulus F) ⊗ FreeMod.of (Vᘁ : A) ⟶ 𝟙_ (Annulus F) :=
    FreeMod.inc ((β_ V (Vᘁ : A)).hom ≫ ε_ V (Vᘁ : A))
  have h : (a ≫ l ≫ b) ⊵ₗ N = a ⊵ₗ N ≫ (αₗ (FreeMod.of V : Annulus F) (FreeMod.of (Vᘁ : A)) N).hom ≫
      (FreeMod.of V : Annulus F) ⊴ₗ loop F V ⊵ₗ N ≫
        (αₗ (FreeMod.of V : Annulus F) (FreeMod.of (Vᘁ : A)) N).inv ≫ b ⊵ₗ N := by
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.whiskerLeft_actionHomLeft]
    simp only [Category.assoc]
  exact (MonoidalLeftAction.comp_actionHomLeft _ _ N).symm.trans
    ((congrArg (· ⊵ₗ N) (inc_ι_comp_unitMap F V)).trans h)

end FurtherNotions.AnnulusCategory

end
