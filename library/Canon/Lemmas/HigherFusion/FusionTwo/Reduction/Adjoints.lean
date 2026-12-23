/-
Adjoints of module transformations through a free retraction.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModuleTwoFunctorEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModuleAdjunction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RetractAdjoint

/-!
# Adjoints through a free retraction

Every module transformation out of a module with a free retraction is a retract of a composite of
the two retraction transformations and the restriction of one out of the regular module, whose
adjoints are lifted from its component at the unit. So it has adjoints as soon as the retraction
and the 1-morphisms of the target have.

* `HigherFusion.ModuleTwoFunctor.hasAdjoints_of_app_unit`: module transformations out of the
  regular module.
* `HigherFusion.Reduction.FreeRetraction.hasAdjoints`: the criterion.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

/-- An adjunction transports along an isomorphism of the right adjoint. -/
def adjOfIsoRight {B : Type u₂} [Bicategory.{w₂, v₂} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}
    (adj : f ⊣ g) (i : g ≅ g') : f ⊣ g' where
  unit := adj.unit ≫ f ◁ i.hom
  counit := i.inv ▷ f ≫ adj.counit
  left_triangle := by
    calc leftZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ f ◁ (i.hom ≫ i.inv) ▷ f ⊗≫ f ◁ adj.counit := by
          rw [leftZigzag]; bicategory
      _ = leftZigzag adj.unit adj.counit := by rw [i.hom_inv_id, leftZigzag]; bicategory
      _ = _ := adj.left_triangle
  right_triangle := by
    calc rightZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = g' ◁ adj.unit ⊗≫ (g' ◁ f ◁ i.hom ≫ i.inv ▷ (f ≫ g')) ⊗≫ adj.counit ▷ g' := by
          rw [rightZigzag]; bicategory
      _ = (g' ◁ adj.unit ≫ i.inv ▷ (f ≫ g)) ⊗≫ ((g ≫ f) ◁ i.hom ≫ adj.counit ▷ g') := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange, rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [i.inv_hom_id]; bicategory

/-- An equivalence has adjoints. -/
theorem IsEquivalence.hasAdjoints {B : Type u₂} [Bicategory.{w₂, v₂} B] {a b : B} {f : a ⟶ b}
    (h : IsEquivalence f) : HasAdjoints f := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  let e := Equivalence.mkOfAdjointifyCounit η ε
  let e' := Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  exact ⟨⟨g, ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩,
    g, ⟨⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom, e'.right_triangle_hom⟩⟩⟩

end CategoryTheory.Bicategory

namespace HigherFusion

namespace ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {F G : ModuleTwoFunctor A B} {θ : F ⟶ G}

/-- Restriction along a module 2-functor keeps adjoints. -/
theorem hasAdjoints_preTransformation (E : ModuleTwoFunctor D A) (h : HasAdjoints θ) :
    HasAdjoints (preTransformation E θ) := by
  obtain ⟨⟨g, ⟨a⟩⟩, g', ⟨a'⟩⟩ := h
  exact ⟨⟨_, ⟨preAdjunction E a⟩⟩, _, ⟨preAdjunction E a'⟩⟩

/-- A module 2-functor keeps adjoints. -/
theorem hasAdjoints_postTransformation (h : HasAdjoints θ) (H : ModuleTwoFunctor B D) :
    HasAdjoints (postTransformation θ H) := by
  obtain ⟨⟨g, ⟨a⟩⟩, g', ⟨a'⟩⟩ := h
  exact ⟨⟨_, ⟨postAdjunction a H⟩⟩, _, ⟨postAdjunction a' H⟩⟩

/-- A module transformation out of the regular module has adjoints when its component at the
unit has and every 1-morphism back at the unit is isomorphic to such a component. -/
theorem hasAdjoints_of_app_unit {F G : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B}
    (θ : F ⟶ G) (h : HasAdjoints (θ.trans.app MC.tensorUnit.unit))
    (hext : ∀ g : G.obj MC.tensorUnit.unit ⟶ F.obj MC.tensorUnit.unit,
      ∃ φ : G ⟶ F, Nonempty (φ.trans.app MC.tensorUnit.unit ≅ g)) :
    HasAdjoints θ := by
  obtain ⟨⟨g, ⟨a⟩⟩, g', ⟨a'⟩⟩ := h
  obtain ⟨φ, ⟨i⟩⟩ := hext g
  obtain ⟨φ', ⟨i'⟩⟩ := hext g'
  exact ⟨⟨φ, (nonempty_adjunction_of_app_unit θ φ (adjOfIsoRight a i.symm))⟩, φ',
    nonempty_adjunction_of_app_unit φ' θ (a'.ofIsoLeft i'.symm)⟩

end ModuleTwoFunctor

namespace Reduction.FreeRetraction

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} [B.IsLinear k]
  (R : FreeRetraction k A)

omit [LocallyLinear k N] [B.IsLinear k] [∀ a b : N, Linear k (a ⟶ b)]
  [∀ a b : N, Preadditive (a ⟶ b)] in
/-- The transformation into the composite has adjoints when `sect` has. -/
theorem hasAdjoints_sectTo (h : HasAdjoints R.sect) (F : ModuleTwoFunctor A B) :
    HasAdjoints (R.sectTo F) :=
  (isEquivalence_of_app (unitFrom F) fun _ => isEquivalence_id _).hasAdjoints.comp
    ((hasAdjoints_postTransformation h F).comp
      (isEquivalence_of_app (R.assocTo F) fun _ => isEquivalence_id _).hasAdjoints)

omit [LocallyLinear k N] [B.IsLinear k] [∀ a b : N, Linear k (a ⟶ b)]
  [∀ a b : N, Preadditive (a ⟶ b)] in
/-- The transformation back has adjoints when `retr` has. -/
theorem hasAdjoints_retrFrom (h : HasAdjoints R.retr) (F : ModuleTwoFunctor A B) :
    HasAdjoints (R.retrFrom F) :=
  (isEquivalence_of_app (R.assocFrom F) fun _ => isEquivalence_id _).hasAdjoints.comp
    ((hasAdjoints_postTransformation h F).comp
      (isEquivalence_of_app (unitTo F) fun _ => isEquivalence_id _).hasAdjoints)

/-- **Module transformations out of a module with a free retraction have adjoints.** -/
theorem hasAdjoints [∀ x y : N, IsIdempotentComplete (x ⟶ y)]
    (hs : HasAdjoints R.sect) (hr : HasAdjoints R.retr)
    (hN : ∀ {x y : N} (f : x ⟶ y), HasAdjoints f)
    {F G : ModuleTwoFunctor A B}
    (hext : ∀ g : (R.free.comp G).obj MC.tensorUnit.unit ⟶ (R.free.comp F).obj MC.tensorUnit.unit,
      ∃ φ : R.free.comp G ⟶ R.free.comp F, Nonempty (φ.trans.app MC.tensorUnit.unit ≅ g))
    (θ : F ⟶ G) : HasAdjoints θ := by
  have : IsIdempotentComplete (G ⟶ F) := isIdempotentComplete_hom k G F
  have h₀ := hasAdjoints_of_app_unit (preTransformation R.free θ) (hN _) hext
  refine HasAdjoints.of_retract ((R.hasAdjoints_sectTo hs F).comp
    ((hasAdjoints_preTransformation R.forget h₀).comp (R.hasAdjoints_retrFrom hr G))) ?_
  let r : Retract θ (θ ≫ R.sectTo G ≫ R.retrFrom G) :=
    { i := (ρ_ θ).inv ≫ θ ◁ R.unitIncl G
      r := θ ◁ R.unitProj G ≫ (ρ_ θ).hom
      retract := by
        rw [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, R.unitIncl_unitProj,
          Bicategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id] }
  exact r.trans (Retract.ofIso ((α_ _ _ _).symm ≪≫
    whiskerRightIso ((R.intertwine F G).app θ).symm (R.retrFrom G) ≪≫ α_ _ _ _))

end Reduction.FreeRetraction

end HigherFusion
