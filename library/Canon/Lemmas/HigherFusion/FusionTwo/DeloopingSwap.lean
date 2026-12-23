/-
The interchange of endomorphisms of the unit of the delooping of a braided category.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwapChoice
import Canon.Lemmas.HigherFusion.InterchangeDelooping

/-!
# The endomorphisms of the unit of a delooping

In the monoidal delooping of a braided category `B` the endomorphisms of the unit object are the
objects of `B`, and their interchange is the braiding of `B`.

## Main results

* `HigherFusion.endSwap_deloop`: the interchange is the braiding.
* `HigherFusion.DeloopingPoints.baseEquiv`: the endomorphisms of the unit are `B`, monoidally.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace HigherFusion

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- In a delooping both unitors at the unit are the unit of `B`. -/
noncomputable abbrev deloopTheta :
    (interchangeDelooping B).tensorUnit.lApp (interchangeDelooping B).tensorUnit.unit ≅
    (interchangeDelooping B).tensorUnit.rApp (interchangeDelooping B).tensorUnit.unit :=
  Iso.refl (𝟙_ B)

omit [BraidedCategory B] in
/-- Conjugating by a comparison of units does nothing. -/
theorem unitConj (c : 𝟙_ B ⊗ 𝟙_ B ≅ 𝟙_ B) {x y : B} (m : 𝟙_ B ⊗ x ⟶ 𝟙_ B ⊗ y) :
    (λ_ x).inv ≫ c.inv ▷ x ≫ (α_ (𝟙_ B) (𝟙_ B) x).hom ≫ 𝟙_ B ◁ m ≫
        (α_ (𝟙_ B) (𝟙_ B) y).inv ≫ c.hom ▷ y ≫ (λ_ y).hom =
      (λ_ x).inv ≫ m ≫ (λ_ y).hom := by
  rw [← Category.assoc (c.inv ▷ x)]
  simp only [← Category.assoc]
  simp only [Category.assoc]
  calc _ = (λ_ x).inv ≫ (c.inv ▷ x ≫ (𝟙_ B ⊗ 𝟙_ B) ◁ ((λ_ x).inv ≫ m ≫ (λ_ y).hom)) ≫
        c.hom ▷ y ≫ (λ_ y).hom := by monoidal
    _ = (λ_ x).inv ≫ (𝟙_ B ◁ ((λ_ x).inv ≫ m ≫ (λ_ y).hom) ≫ c.inv ▷ y) ≫
        c.hom ▷ y ≫ (λ_ y).hom := by rw [whisker_exchange]
    _ = _ := by simp

/-- The left unit comparison at a 1-morphism. -/
theorem deloop_lNat {X X' : MonoidalSingleObj B} (f : X ⟶ X') :
    (deloopTensorUnit B).lNat f = ρ_ (𝟙_ B ⊗ (f : B)) ≪≫ λ_ (f : B) ≪≫ (λ_ (f : B)).symm := rfl

/-- The right unit comparison at a 1-morphism. -/
theorem deloop_rNat {X X' : MonoidalSingleObj B} (f : X ⟶ X') :
    (deloopTensorUnit B).rNat f = ρ_ ((f : B) ⊗ 𝟙_ B) ≪≫ ρ_ (f : B) ≪≫ (λ_ (f : B)).symm := rfl

/-- The interchange of two 1-endomorphisms, for one identification of the unitors. -/
theorem endSwap_deloopTheta (f g : EndMonoidal (interchangeDelooping B).tensorUnit.unit) :
    (((interchangeDelooping B).tensorUnit.endSwap deloopTheta f g).hom : (f : B) ⊗ g ⟶ (g : B) ⊗ f) =
      (β_ (f : B) (g : B)).hom := by
  have hl : (((interchangeDelooping B).tensorUnit.endTensorLeftFirst deloopTheta f g).hom :
      𝟙_ B ⊗ ((f:B) ⊗ g) ⟶ ((f:B) ⊗ g) ⊗ 𝟙_ B) = (λ_ _).hom ≫ (ρ_ _).inv := by
    change (α_ (𝟙_ B) (f : B) g).inv ≫
        ((ρ_ ((f : B) ⊗ 𝟙_ B)) ≪≫ ρ_ (f : B) ≪≫ (λ_ (f : B)).symm).inv ▷ (g : B) ≫
        (α_ ((f : B) ⊗ 𝟙_ B) (𝟙_ B) g).hom ≫
        ((f : B) ⊗ 𝟙_ B) ◁ (𝟙 (𝟙_ B) ▷ (g : B) ≫
          (ρ_ (𝟙_ B ⊗ (g : B)) ≪≫ λ_ (g : B) ≪≫ (λ_ (g : B)).symm).inv ≫
            (𝟙_ B ⊗ (g : B)) ◁ 𝟙 (𝟙_ B)) ≫
        (α_ ((f : B) ⊗ 𝟙_ B) (𝟙_ B ⊗ g) (𝟙_ B)).inv ≫
        (tensorδ (f : B) (𝟙_ B) (𝟙_ B) g ≫ ((ρ_ (f : B)).hom ⊗ₘ (λ_ (g : B)).hom)) ▷ 𝟙_ B = _
    simp only [tensorδ, (braiding_unit_unit B).2, Iso.trans_inv, Iso.symm_inv]
    monoidal
  have hr : (((interchangeDelooping B).tensorUnit.endTensorRightFirst deloopTheta f g).inv :
      ((f:B) ⊗ g) ⊗ 𝟙_ B ⟶ 𝟙_ B ⊗ ((g:B) ⊗ f)) = (ρ_ _).hom ≫ (β_ (f:B) g).hom ≫ (λ_ _).inv := by
    simp only [CategoryTheory.TensorUnit.endTensorRightFirst, Iso.trans_inv, Iso.symm_inv,
      Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_inv]
    change (((((((λ_ (f : B)).inv ⊗ₘ (ρ_ (g : B)).inv) ≫ tensorμ (𝟙_ B) (f : B) g (𝟙_ B)) ▷ 𝟙_ B ≫
        (α_ (𝟙_ B ⊗ (g : B)) ((f : B) ⊗ 𝟙_ B) (𝟙_ B)).hom) ≫
        (𝟙_ B ⊗ (g : B)) ◁ ((ρ_ ((f : B) ⊗ 𝟙_ B)) ≪≫ ρ_ (f : B) ≪≫ (λ_ (f : B)).symm).hom) ≫
        (α_ (𝟙_ B ⊗ (g : B)) (𝟙_ B) f).inv) ≫
        (((𝟙_ B ⊗ (g : B)) ◁ 𝟙 (𝟙_ B) ≫
          (ρ_ (𝟙_ B ⊗ (g : B)) ≪≫ λ_ (g : B) ≪≫ (λ_ (g : B)).symm).hom) ≫
            𝟙 (𝟙_ B) ▷ (g : B)) ▷ (f : B)) ≫
        (α_ (𝟙_ B) (g : B) f).hom = _
    simp only [tensorμ, Iso.trans_hom, Iso.symm_hom]
    monoidal
  let U := (interchangeDelooping B).tensorUnit
  let c : 𝟙_ B ⊗ 𝟙_ B ≅ 𝟙_ B := U.rCounitIso U.unit
  refine Eq.trans (Eq.trans ?_ (unitConj c
    (((λ_ ((f : B) ⊗ g)).hom ≫ (ρ_ _).inv) ≫
      ((ρ_ ((f : B) ⊗ g)).hom ≫ (β_ (f : B) g).hom ≫ (λ_ _).inv)))) (by simp)
  refine Eq.trans rfl (congrArg (fun m => (λ_ ((f : B) ⊗ g)).inv ≫ c.inv ▷ _ ≫ (α_ _ _ _).hom ≫
    𝟙_ B ◁ m ≫ (α_ _ _ _).inv ≫ c.hom ▷ _ ≫ (λ_ ((g : B) ⊗ f)).hom)
    (congrArg₂ (fun (a : 𝟙_ B ⊗ ((f : B) ⊗ g) ⟶ ((f : B) ⊗ g) ⊗ 𝟙_ B)
      (b : ((f : B) ⊗ g) ⊗ 𝟙_ B ⟶ 𝟙_ B ⊗ ((g : B) ⊗ f)) => a ≫ b) hl hr))

/-- On the endomorphisms of the unit of a delooping the interchange is the braiding of `B`,
whatever the identification of the unitors. -/
theorem endSwap_deloop (θ) (f g : EndMonoidal (interchangeDelooping B).tensorUnit.unit) :
    (((interchangeDelooping B).tensorUnit.endSwap θ f g).hom : (f : B) ⊗ g ⟶ (g : B) ⊗ f) =
      (β_ (f : B) (g : B)).hom :=
  (congrArg (fun x => x.hom) (UnitBraiding.endSwap_eq_endSwap (interchangeDelooping B).tensorUnit
    deloopTheta θ f g)).trans (endSwap_deloopTheta f g)

namespace DeloopingPoints

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {k : Type w} [Field k] [Preadditive B] [Linear k B]

variable (B) in
/-- The endomorphisms of the unit of the delooping, composed by composition of 1-morphisms. -/
def Pts : Type u := EndMonoidal (interchangeDelooping B).tensorUnit.unit

/-- The category of endomorphisms of the unit. -/
noncomputable instance ptsCategory : Category.{v} (Pts B) :=
  instCategoryEndMonoidal (interchangeDelooping B).tensorUnit.unit

/-- Composition as tensor product. -/
noncomputable instance ptsMonoidal : MonoidalCategory (Pts B) :=
  instMonoidalCategoryHom (interchangeDelooping B).tensorUnit.unit

/-- The addition of 2-morphisms. -/
noncomputable instance ptsPreadditive : Preadditive (Pts B) :=
  inferInstanceAs (Preadditive ((interchangeDelooping B).tensorUnit.unit ⟶
    (interchangeDelooping B).tensorUnit.unit))

/-- The scalar multiplication of 2-morphisms. -/
noncomputable instance ptsLinear : Linear k (Pts B) :=
  inferInstanceAs (Linear k ((interchangeDelooping B).tensorUnit.unit ⟶
    (interchangeDelooping B).tensorUnit.unit))

/-- The endomorphisms of the unit of a delooping, as objects of `B`. -/
def toBase : Pts B ⥤ B where
  obj f := f
  map η := η
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Objects of `B`, as endomorphisms of the unit of its delooping. -/
def ofBase : B ⥤ Pts B where
  obj f := f
  map η := η
  map_id _ := rfl
  map_comp _ _ := rfl

omit [Preadditive B] [BraidedCategory B] in
/-- The coherence of a functor that is the identity on objects and morphisms. -/
theorem strict_assoc (f g h : B) :
    𝟙 (f ⊗ g) ▷ h ≫ 𝟙 ((f ⊗ g) ⊗ h) ≫ (α_ f g h).hom =
      (α_ f g h).hom ≫ f ◁ 𝟙 (g ⊗ h) ≫ 𝟙 (f ⊗ g ⊗ h) := by
  simp

omit [Preadditive B] [BraidedCategory B] in
/-- Its unit coherences. -/
theorem strict_unit (f : B) :
    (λ_ f).hom = 𝟙 (𝟙_ B) ▷ f ≫ 𝟙 (𝟙_ B ⊗ f) ≫ (λ_ f).hom ∧
      (ρ_ f).hom = f ◁ 𝟙 (𝟙_ B) ≫ 𝟙 (f ⊗ 𝟙_ B) ≫ (ρ_ f).hom := by
  simp

/-- Composition of endomorphisms of the unit is the tensor product of `B`. -/
noncomputable instance toBaseMonoidal : (toBase (B := B)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun f g h => strict_assoc (f : B) g h
      left_unitality := fun f => (strict_unit (f : B)).1
      right_unitality := fun f => (strict_unit (f : B)).2 }

/-- The tensor product of `B` is composition of endomorphisms of the unit. -/
noncomputable instance ofBaseMonoidal : (ofBase (B := B)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun f g h => strict_assoc (f : B) g h
      left_unitality := fun f => (strict_unit (f : B)).1
      right_unitality := fun f => (strict_unit (f : B)).2 }

/-- The endomorphisms of the unit of a delooping are `B`. -/
noncomputable def baseEquiv : Pts B ≌ B where
  functor := toBase
  inverse := ofBase
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

end DeloopingPoints

end HigherFusion
