/-
Tensor products of free bimodules with bimodules that are free on the right.
-/
import Canon.Lemmas.Bimod.FreeUnitTensor

/-!
# Tensoring a free bimodule with a bimodule that is free on the right

Let `R`, `S`, `T` be algebras of a monoidal category and `N` an `S`-`T`-bimodule that is free as a
right module, `N ≅ W ⊗ T`.  Then the tensor product over `S` of the free bimodule `R ⊗ (X ⊗ S)` with
`N` is the free bimodule `R ⊗ ((X ⊗ W) ⊗ T)` (`nonempty_free_tensorBimod_iso`).
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace FurtherProofs.StrongFrobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S T : Mon C} (N : Bimod S T)
  {W : C} (θ : W ⊗ T.X ≅ N.X) (R : Mon C) (X : C)

/-- The action of `S` on `N`, read in the free right module `W ⊗ T`:
`(r ⊗ (x ⊗ s)) ⊗ n ↦ r ⊗ ((x ⊗ w) ⊗ t)` when `s n` is `w ⊗ t`. -/
def freeRightAct : (R.X ⊗ (X ⊗ S.X)) ⊗ N.X ⟶ R.X ⊗ ((X ⊗ W) ⊗ T.X) :=
  𝟙 _ ⊗≫ R.X ◁ X ◁ (N.actLeft ≫ θ.inv) ⊗≫ 𝟙 _

/-- The insertion of a unit: `r ⊗ ((x ⊗ w) ⊗ t) ↦ (r ⊗ (x ⊗ 1)) ⊗ n` when `n` is `w ⊗ t`. -/
def freeRightIns : R.X ⊗ ((X ⊗ W) ⊗ T.X) ⟶ (R.X ⊗ (X ⊗ S.X)) ⊗ N.X :=
  𝟙 _ ⊗≫ R.X ◁ X ◁ (θ.hom ≫ (λ_ N.X).inv ≫ η[S.X] ▷ N.X) ⊗≫ 𝟙 _

/-- The section `(r ⊗ (x ⊗ s)) ⊗ n ↦ ((r ⊗ (x ⊗ 1)) ⊗ s) ⊗ n` of the right action of `S` on the free
bimodule. -/
def freeRightSec : (R.X ⊗ (X ⊗ S.X)) ⊗ N.X ⟶ ((R.X ⊗ (X ⊗ S.X)) ⊗ S.X) ⊗ N.X :=
  𝟙 _ ⊗≫ (R.X ◁ X ◁ ((λ_ S.X).inv ≫ η[S.X] ▷ S.X)) ▷ N.X ⊗≫ 𝟙 _

/-- The action on `N` is balanced over `S`. -/
theorem freeRightAct_balanced :
    ((α_ R.X (X ⊗ S.X) S.X).hom ≫ R.X ◁ ((α_ X S.X S.X).hom ≫ X ◁ μ[S.X])) ▷ N.X ≫
        freeRightAct N θ R X =
      (α_ (R.X ⊗ (X ⊗ S.X)) S.X N.X).hom ≫ (R.X ⊗ (X ⊗ S.X)) ◁ N.actLeft ≫
        freeRightAct N θ R X := by
  calc ((α_ R.X (X ⊗ S.X) S.X).hom ≫ R.X ◁ ((α_ X S.X S.X).hom ≫ X ◁ μ[S.X])) ▷ N.X ≫
        freeRightAct N θ R X
      = 𝟙 _ ⊗≫ R.X ◁ X ◁ ((μ[S.X] ▷ N.X ≫ N.actLeft) ≫ θ.inv) ⊗≫ 𝟙 _ := by
        simp only [freeRightAct]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ X ◁ (((α_ S.X S.X N.X).hom ≫ S.X ◁ N.actLeft ≫ N.actLeft) ≫ θ.inv) ⊗≫
          𝟙 _ := by
        rw [N.left_assoc]
    _ = (α_ (R.X ⊗ (X ⊗ S.X)) S.X N.X).hom ≫ (R.X ⊗ (X ⊗ S.X)) ◁ N.actLeft ≫
        freeRightAct N θ R X := by
        simp only [freeRightAct]; monoidal

/-- The action on `N` is linear on the left. -/
theorem freeRightAct_actLeft :
    (α_ R.X (R.X ⊗ (X ⊗ S.X)) N.X).inv ≫
        ((α_ R.X R.X (X ⊗ S.X)).inv ≫ μ[R.X] ▷ (X ⊗ S.X)) ▷ N.X ≫ freeRightAct N θ R X =
      R.X ◁ freeRightAct N θ R X ≫ (α_ R.X R.X ((X ⊗ W) ⊗ T.X)).inv ≫
        μ[R.X] ▷ ((X ⊗ W) ⊗ T.X) := by
  calc (α_ R.X (R.X ⊗ (X ⊗ S.X)) N.X).inv ≫
        ((α_ R.X R.X (X ⊗ S.X)).inv ≫ μ[R.X] ▷ (X ⊗ S.X)) ▷ N.X ≫ freeRightAct N θ R X
      = 𝟙 _ ⊗≫ (μ[R.X] ▷ (X ⊗ (S.X ⊗ N.X)) ≫ R.X ◁ X ◁ (N.actLeft ≫ θ.inv)) ⊗≫ 𝟙 _ := by
        simp only [freeRightAct]; monoidal
    _ = 𝟙 _ ⊗≫ ((R.X ⊗ R.X) ◁ X ◁ (N.actLeft ≫ θ.inv) ≫ μ[R.X] ▷ (X ⊗ (W ⊗ T.X))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = R.X ◁ freeRightAct N θ R X ≫ (α_ R.X R.X ((X ⊗ W) ⊗ T.X)).inv ≫
        μ[R.X] ▷ ((X ⊗ W) ⊗ T.X) := by
        simp only [freeRightAct]; monoidal

/-- The unit insertion is linear on the left. -/
theorem freeRightIns_actLeft :
    ((α_ R.X R.X ((X ⊗ W) ⊗ T.X)).inv ≫ μ[R.X] ▷ ((X ⊗ W) ⊗ T.X)) ≫ freeRightIns N θ R X =
      R.X ◁ freeRightIns N θ R X ≫ (α_ R.X (R.X ⊗ (X ⊗ S.X)) N.X).inv ≫
        ((α_ R.X R.X (X ⊗ S.X)).inv ≫ μ[R.X] ▷ (X ⊗ S.X)) ▷ N.X := by
  calc ((α_ R.X R.X ((X ⊗ W) ⊗ T.X)).inv ≫ μ[R.X] ▷ ((X ⊗ W) ⊗ T.X)) ≫ freeRightIns N θ R X
      = 𝟙 _ ⊗≫ (μ[R.X] ▷ (X ⊗ (W ⊗ T.X)) ≫
          R.X ◁ X ◁ (θ.hom ≫ (λ_ N.X).inv ≫ η[S.X] ▷ N.X)) ⊗≫ 𝟙 _ := by
        simp only [freeRightIns]; monoidal
    _ = 𝟙 _ ⊗≫ ((R.X ⊗ R.X) ◁ X ◁ (θ.hom ≫ (λ_ N.X).inv ≫ η[S.X] ▷ N.X) ≫
          μ[R.X] ▷ (X ⊗ (S.X ⊗ N.X))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = R.X ◁ freeRightIns N θ R X ≫ (α_ R.X (R.X ⊗ (X ⊗ S.X)) N.X).inv ≫
        ((α_ R.X R.X (X ⊗ S.X)).inv ≫ μ[R.X] ▷ (X ⊗ S.X)) ▷ N.X := by
        simp only [freeRightIns]; monoidal

/-- Inserting a unit and letting it act is the identity. -/
theorem freeRightIns_freeRightAct :
    freeRightIns N θ R X ≫ freeRightAct N θ R X = 𝟙 (R.X ⊗ ((X ⊗ W) ⊗ T.X)) := by
  calc freeRightIns N θ R X ≫ freeRightAct N θ R X
      = 𝟙 _ ⊗≫ R.X ◁ X ◁ (θ.hom ≫ (λ_ N.X).inv ≫ (η[S.X] ▷ N.X ≫ N.actLeft) ≫ θ.inv) ⊗≫ 𝟙 _ := by
        simp only [freeRightIns, freeRightAct]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ X ◁ (𝟙 (W ⊗ T.X)) ⊗≫ 𝟙 _ := by
        rw [N.one_actLeft, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
    _ = 𝟙 (R.X ⊗ ((X ⊗ W) ⊗ T.X)) := by monoidal

/-- Acting on `N` and inserting a unit moves the right factor of the free bimodule to `N`:
`(r ⊗ (x ⊗ s)) ⊗ n` goes to `(r ⊗ (x ⊗ 1)) ⊗ s n`. -/
theorem freeRightAct_freeRightIns :
    freeRightAct N θ R X ≫ freeRightIns N θ R X =
      freeRightSec N R X ≫ (α_ (R.X ⊗ (X ⊗ S.X)) S.X N.X).hom ≫
        (R.X ⊗ (X ⊗ S.X)) ◁ N.actLeft := by
  calc freeRightAct N θ R X ≫ freeRightIns N θ R X
      = 𝟙 _ ⊗≫ R.X ◁ X ◁ (N.actLeft ≫ (θ.inv ≫ θ.hom) ≫ (λ_ N.X).inv ≫ η[S.X] ▷ N.X) ⊗≫ 𝟙 _ := by
        simp only [freeRightIns, freeRightAct]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ X ◁ (𝟙_ C ◁ N.actLeft ≫ η[S.X] ▷ N.X) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ X ◁ (η[S.X] ▷ (S.X ⊗ N.X) ≫ S.X ◁ N.actLeft) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = freeRightSec N R X ≫ (α_ (R.X ⊗ (X ⊗ S.X)) S.X N.X).hom ≫
        (R.X ⊗ (X ⊗ S.X)) ◁ N.actLeft := by
        simp only [freeRightSec]; monoidal

/-- The section is a section of the right action of `S` on the free bimodule. -/
theorem freeRightSec_actRight :
    freeRightSec N R X ≫
        ((α_ R.X (X ⊗ S.X) S.X).hom ≫ R.X ◁ ((α_ X S.X S.X).hom ≫ X ◁ μ[S.X])) ▷ N.X =
      𝟙 ((R.X ⊗ (X ⊗ S.X)) ⊗ N.X) := by
  calc freeRightSec N R X ≫
        ((α_ R.X (X ⊗ S.X) S.X).hom ≫ R.X ◁ ((α_ X S.X S.X).hom ≫ X ◁ μ[S.X])) ▷ N.X
      = 𝟙 _ ⊗≫ (R.X ◁ X ◁ ((λ_ S.X).inv ≫ η[S.X] ▷ S.X ≫ μ[S.X])) ▷ N.X ⊗≫ 𝟙 _ := by
        simp only [freeRightSec]; monoidal
    _ = 𝟙 _ ⊗≫ (R.X ◁ X ◁ ((λ_ S.X).inv ≫ (λ_ S.X).hom)) ▷ N.X ⊗≫ 𝟙 _ := by rw [MonObj.one_mul]
    _ = 𝟙 ((R.X ⊗ (X ⊗ S.X)) ⊗ N.X) := by monoidal

section Right

variable (hθ : θ.hom ▷ T.X ≫ N.actRight = (α_ W T.X T.X).hom ≫ W ◁ μ[T.X] ≫ θ.hom)

include hθ

/-- The inverse of an isomorphism of right modules is linear. -/
theorem inv_actRight : N.actRight ≫ θ.inv = θ.inv ▷ T.X ≫ (α_ W T.X T.X).hom ≫ W ◁ μ[T.X] := by
  rw [← cancel_epi (θ.hom ▷ T.X), reassoc_of% hθ, Iso.hom_inv_id, Category.comp_id,
    hom_inv_whiskerRight_assoc]

/-- The action on `N` is linear on the right. -/
theorem freeRightAct_actRight :
    (α_ (R.X ⊗ (X ⊗ S.X)) N.X T.X).hom ≫ (R.X ⊗ (X ⊗ S.X)) ◁ N.actRight ≫ freeRightAct N θ R X =
      freeRightAct N θ R X ▷ T.X ≫ (α_ R.X ((X ⊗ W) ⊗ T.X) T.X).hom ≫
        R.X ◁ ((α_ (X ⊗ W) T.X T.X).hom ≫ (X ⊗ W) ◁ μ[T.X]) := by
  calc (α_ (R.X ⊗ (X ⊗ S.X)) N.X T.X).hom ≫ (R.X ⊗ (X ⊗ S.X)) ◁ N.actRight ≫
        freeRightAct N θ R X
      = 𝟙 _ ⊗≫ R.X ◁ X ◁ (((α_ S.X N.X T.X).hom ≫ S.X ◁ N.actRight ≫ N.actLeft) ≫ θ.inv) ⊗≫
          𝟙 _ := by
        simp only [freeRightAct]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ X ◁ (N.actLeft ▷ T.X ≫ N.actRight ≫ θ.inv) ⊗≫ 𝟙 _ := by
        rw [← N.middle_assoc, Category.assoc]
    _ = 𝟙 _ ⊗≫ R.X ◁ X ◁ (N.actLeft ▷ T.X ≫ θ.inv ▷ T.X ≫ (α_ W T.X T.X).hom ≫ W ◁ μ[T.X]) ⊗≫
          𝟙 _ := by
        rw [inv_actRight N θ hθ]
    _ = freeRightAct N θ R X ▷ T.X ≫ (α_ R.X ((X ⊗ W) ⊗ T.X) T.X).hom ≫
        R.X ◁ ((α_ (X ⊗ W) T.X T.X).hom ≫ (X ⊗ W) ◁ μ[T.X]) := by
        simp only [freeRightAct]; monoidal

/-- The unit insertion is linear on the right. -/
theorem freeRightIns_actRight :
    ((α_ R.X ((X ⊗ W) ⊗ T.X) T.X).hom ≫ R.X ◁ ((α_ (X ⊗ W) T.X T.X).hom ≫ (X ⊗ W) ◁ μ[T.X])) ≫
        freeRightIns N θ R X =
      freeRightIns N θ R X ▷ T.X ≫ (α_ (R.X ⊗ (X ⊗ S.X)) N.X T.X).hom ≫
        (R.X ⊗ (X ⊗ S.X)) ◁ N.actRight := by
  calc ((α_ R.X ((X ⊗ W) ⊗ T.X) T.X).hom ≫
        R.X ◁ ((α_ (X ⊗ W) T.X T.X).hom ≫ (X ⊗ W) ◁ μ[T.X])) ≫ freeRightIns N θ R X
      = 𝟙 _ ⊗≫ R.X ◁ X ◁ (((α_ W T.X T.X).hom ≫ W ◁ μ[T.X] ≫ θ.hom) ≫ (λ_ N.X).inv ≫
          η[S.X] ▷ N.X) ⊗≫ 𝟙 _ := by
        simp only [freeRightIns]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ X ◁ θ.hom ▷ T.X ⊗≫ R.X ◁ X ◁ (𝟙_ C ◁ N.actRight ≫ η[S.X] ▷ N.X) ⊗≫
          𝟙 _ := by
        rw [← hθ]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ X ◁ θ.hom ▷ T.X ⊗≫ R.X ◁ X ◁ (η[S.X] ▷ (N.X ⊗ T.X) ≫ S.X ◁ N.actRight) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = freeRightIns N θ R X ▷ T.X ≫ (α_ (R.X ⊗ (X ⊗ S.X)) N.X T.X).hom ≫
        (R.X ⊗ (X ⊗ S.X)) ◁ N.actRight := by
        simp only [freeRightIns]; monoidal

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product of a free bimodule with a bimodule that is free on `W` as a right module is
the free bimodule on `X ⊗ W`. -/
theorem nonempty_free_tensorBimod_iso :
    Nonempty ((Bimod.free R S X).tensorBimod N ≅ Bimod.free R T (X ⊗ W)) :=
  Bimod.nonempty_tensorBimod_iso_of_section_right (Bimod.free R S X) N (Bimod.free R T (X ⊗ W))
    (freeRightAct N θ R X) (freeRightIns N θ R X) (freeRightSec N R X)
    (freeRightAct_balanced N θ R X) (freeRightAct_actLeft N θ R X)
    (freeRightAct_actRight N θ R X hθ) (freeRightIns_actLeft N θ R X)
    (freeRightIns_actRight N θ R X hθ) (freeRightIns_freeRightAct N θ R X)
    (freeRightAct_freeRightIns N θ R X) (freeRightSec_actRight N R X)

end Right

end FurtherProofs.StrongFrobenius
