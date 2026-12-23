/-
Monoidal functors into the category of local modules over a commutative algebra.
-/
import Canon.TensorCat.LocalModule.Braided

/-!
# Monoidal functors to local modules

Let `B` be a commutative algebra in a braided monoidal category `D`. A functor `G` from a monoidal
category to the local modules over `B` is monoidal if its composite with the forgetful functor is lax
monoidal in a way that exhibits `G (X ⊗ Y)` as the tensor product over `B` of `G X` and `G Y`, and
the image of the unit as `B`.

* `Published.LocalModule.IsLaxLift` is this condition.
* `Published.LocalModule.IsLaxLift.coreMonoidal` is the monoidal structure.
* `Published.LocalModule.IsLaxLift.braided` is its braided structure if the comparisons are compatible with
  the braidings.
-/

universe v₁ u₁ v u

open CategoryTheory MonoidalCategory BraidedCategory Limits TensorCat

namespace Published.LocalModule

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
variable {B : D} [MonObj B]
variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]

omit [MonoidalCategory D] [BraidedCategory D] in
/-- Two epimorphisms that factor through each other have isomorphic targets. -/
theorem isIso_of_epi {P X Y : D} (p : P ⟶ X) (q : P ⟶ Y) [Epi p] [Epi q] {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : p ≫ f = q) (hg : q ≫ g = p) : IsIso f :=
  ⟨g, by rw [← cancel_epi p, reassoc_of% hf, hg, Category.comp_id],
    by rw [← cancel_epi q, reassoc_of% hg, hf, Category.comp_id]⟩

section Comparison

variable (G : E ⥤ LocalMod B) [(G ⋙ LocalMod.forget B).LaxMonoidal]

/-- The unit comparison of the composite with the forgetful functor. -/
def compOne : 𝟙_ D ⟶ (G.obj (𝟙_ E)).X :=
  Functor.LaxMonoidal.ε (G ⋙ LocalMod.forget B)

/-- The tensor comparison of the composite with the forgetful functor. -/
def compTensor (X Y : E) : (G.obj X).X ⊗ (G.obj Y).X ⟶ (G.obj (X ⊗ Y)).X :=
  Functor.LaxMonoidal.μ (G ⋙ LocalMod.forget B) X Y

@[reassoc]
theorem compTensor_natural_left {X X' : E} (f : X ⟶ X') (Y : E) :
    (G.map f).1 ▷ (G.obj Y).X ≫ compTensor G X' Y = compTensor G X Y ≫ (G.map (f ▷ Y)).1 :=
  Functor.LaxMonoidal.μ_natural_left (F := G ⋙ LocalMod.forget B) f Y

@[reassoc]
theorem compTensor_natural_right (X : E) {Y Y' : E} (f : Y ⟶ Y') :
    (G.obj X).X ◁ (G.map f).1 ≫ compTensor G X Y' = compTensor G X Y ≫ (G.map (X ◁ f)).1 :=
  Functor.LaxMonoidal.μ_natural_right (F := G ⋙ LocalMod.forget B) X f

@[reassoc]
theorem compTensor_associativity (X Y Z : E) :
    compTensor G X Y ▷ (G.obj Z).X ≫ compTensor G (X ⊗ Y) Z ≫ (G.map (α_ X Y Z).hom).1 =
      (α_ (G.obj X).X (G.obj Y).X (G.obj Z).X).hom ≫
        (G.obj X).X ◁ compTensor G Y Z ≫ compTensor G X (Y ⊗ Z) :=
  Functor.LaxMonoidal.associativity (F := G ⋙ LocalMod.forget B) X Y Z

@[reassoc]
theorem compTensor_left_unitality (X : E) :
    compOne G ▷ (G.obj X).X ≫ compTensor G (𝟙_ E) X ≫ (G.map (λ_ X).hom).1 =
      (λ_ (G.obj X).X).hom :=
  (Functor.LaxMonoidal.left_unitality (F := G ⋙ LocalMod.forget B) X).symm

@[reassoc]
theorem compTensor_right_unitality (X : E) :
    (G.obj X).X ◁ compOne G ≫ compTensor G X (𝟙_ E) ≫ (G.map (ρ_ X).hom).1 =
      (ρ_ (G.obj X).X).hom :=
  (Functor.LaxMonoidal.right_unitality (F := G ⋙ LocalMod.forget B) X).symm

/-- The morphism of modules from `B` to `G 𝟙` given by the unit comparison. -/
def unitHom : B ⟶ (G.obj (𝟙_ E)).X :=
  (λ_ B).inv ≫ compOne G ▷ B ≫ (G.obj (𝟙_ E)).act

/-- The unit of `B` is sent to the unit comparison. -/
@[reassoc]
theorem one_unitHom : (MonObj.one : 𝟙_ D ⟶ B) ≫ unitHom G = compOne G := by
  rw [unitHom, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, (G.obj (𝟙_ E)).act_one]
  simp [unitors_inv_equal]

/-- The morphism from `B` to `G 𝟙` commutes with the actions. -/
@[reassoc]
theorem mul_unitHom : MonObj.mul ≫ unitHom G = unitHom G ▷ B ≫ (G.obj (𝟙_ E)).act := by
  rw [unitHom, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, (G.obj (𝟙_ E)).act_mul]
  simp

end Comparison

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [IsCommMonObj B]

/-- The morphism out of `M ⊗_B N` induced by a morphism out of `M ⊗ N` that does not see on which factor
`B` acts. -/
noncomputable def descTensor {M N : LocalMod B} {Z : D} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X B N.X).hom ≫ M.X ◁ ((β_ B N.X).hom ≫ N.act) ≫ f) :
    (M ⊗ N).X ⟶ Z :=
  coequalizer.desc (f := M.act ▷ N.X) (g := (α_ M.X B N.X).hom ≫ M.X ◁ N.toBimod.actLeft) f
    (h.trans (Category.assoc _ _ _).symm)

/-- The induced morphism restricts to the given one. -/
@[reassoc]
theorem tensorπ_descTensor {M N : LocalMod B} {Z : D} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X B N.X).hom ≫ M.X ◁ ((β_ B N.X).hom ≫ N.act) ≫ f) :
    LocalMod.tensorπ M N ≫ descTensor f h = f :=
  LocalMod.tensorπ_desc f h

/-- The composite of a functor `G` with the forgetful functor from local modules over `B` is lax
monoidal, `G (X ⊗ Y)` is the tensor product over `B` of `G X` and `G Y`, and `G 𝟙` is `B`. In order:
the tensor comparison does not see on which factor `B` acts, on `G (X ⊗ Y)` the algebra acts through the
second factor, and the morphisms `G X ⊗_B G Y ⟶ G (X ⊗ Y)` and `B ⟶ G 𝟙` are isomorphisms. -/
def IsLaxLift (G : E ⥤ LocalMod B) [(G ⋙ LocalMod.forget B).LaxMonoidal] : Prop :=
  ∃ balanced : ∀ X Y : E, (G.obj X).act ▷ (G.obj Y).X ≫ compTensor G X Y =
      (α_ (G.obj X).X B (G.obj Y).X).hom ≫
        (G.obj X).X ◁ ((β_ B (G.obj Y).X).hom ≫ (G.obj Y).act) ≫ compTensor G X Y,
    (∀ X Y : E, compTensor G X Y ▷ B ≫ (G.obj (X ⊗ Y)).act =
      (α_ (G.obj X).X (G.obj Y).X B).hom ≫ (G.obj X).X ◁ (G.obj Y).act ≫ compTensor G X Y) ∧
    (∀ X Y : E, IsIso (descTensor (compTensor G X Y) (balanced X Y))) ∧ IsIso (unitHom G)

namespace IsLaxLift

variable {G : E ⥤ LocalMod B} [(G ⋙ LocalMod.forget B).LaxMonoidal]

theorem mk (balanced : ∀ X Y : E, (G.obj X).act ▷ (G.obj Y).X ≫ compTensor G X Y =
      (α_ (G.obj X).X B (G.obj Y).X).hom ≫
        (G.obj X).X ◁ ((β_ B (G.obj Y).X).hom ≫ (G.obj Y).act) ≫ compTensor G X Y)
    (act_comparison : ∀ X Y : E, compTensor G X Y ▷ B ≫ (G.obj (X ⊗ Y)).act =
      (α_ (G.obj X).X (G.obj Y).X B).hom ≫ (G.obj X).X ◁ (G.obj Y).act ≫ compTensor G X Y)
    (isIso : ∀ X Y : E, IsIso (descTensor (compTensor G X Y) (balanced X Y)))
    (isIso_unit : IsIso (unitHom G)) : IsLaxLift G :=
  Exists.intro balanced ⟨act_comparison, isIso, isIso_unit⟩

/-- The tensor comparison does not see on which factor `B` acts. -/
theorem balanced (h : IsLaxLift G) (X Y : E) : (G.obj X).act ▷ (G.obj Y).X ≫ compTensor G X Y =
    (α_ (G.obj X).X B (G.obj Y).X).hom ≫
      (G.obj X).X ◁ ((β_ B (G.obj Y).X).hom ≫ (G.obj Y).act) ≫ compTensor G X Y :=
  h.1 X Y

/-- On the tensor product `B` acts through the second factor. -/
theorem act_comparison (h : IsLaxLift G) (X Y : E) :
    compTensor G X Y ▷ B ≫ (G.obj (X ⊗ Y)).act =
      (α_ (G.obj X).X (G.obj Y).X B).hom ≫ (G.obj X).X ◁ (G.obj Y).act ≫ compTensor G X Y :=
  h.2.1 X Y

/-- The morphism `G X ⊗_B G Y ⟶ G (X ⊗ Y)` of the underlying objects induced by the lax monoidal
structure. -/
noncomputable def tensorHom (h : IsLaxLift G) (X Y : E) :
    (G.obj X ⊗ G.obj Y).X ⟶ (G.obj (X ⊗ Y)).X :=
  descTensor (compTensor G X Y) (h.balanced X Y)

/-- The induced morphism restricts to the comparison of the lax monoidal structure. -/
@[reassoc]
theorem tensorπ_tensorHom (h : IsLaxLift G) (X Y : E) :
    LocalMod.tensorπ (G.obj X) (G.obj Y) ≫ h.tensorHom X Y = compTensor G X Y :=
  tensorπ_descTensor _ _

/-- The induced morphism is a morphism of modules. -/
theorem act_tensorHom (h : IsLaxLift G) (X Y : E) :
    (G.obj X ⊗ G.obj Y).act ≫ h.tensorHom X Y =
      h.tensorHom X Y ▷ B ≫ (G.obj (X ⊗ Y)).act := by
  rw [← cancel_epi (LocalMod.tensorπ (G.obj X) (G.obj Y) ▷ B), LocalMod.tensorπ_act_assoc,
    h.tensorπ_tensorHom, ← comp_whiskerRight_assoc, h.tensorπ_tensorHom, h.act_comparison]

/-- The comparison isomorphism `G X ⊗_B G Y ≅ G (X ⊗ Y)` of local modules. -/
noncomputable def tensorIso (h : IsLaxLift G) (X Y : E) : G.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y) :=
  LocalMod.isoMk (@asIso _ _ _ _ (h.tensorHom X Y) (h.2.2.1 X Y)) (h.act_tensorHom X Y)

/-- The comparison isomorphism `B ≅ G 𝟙` of local modules. -/
noncomputable def unitIso (h : IsLaxLift G) : 𝟙_ (LocalMod B) ≅ G.obj (𝟙_ E) :=
  LocalMod.isoMk (@asIso _ _ _ _ (unitHom G) h.2.2.2) (mul_unitHom G)

/-- The comparison isomorphism restricts to the comparison of the lax monoidal structure. -/
@[reassoc]
theorem tensorπ_tensorIso (h : IsLaxLift G) (X Y : E) :
    LocalMod.tensorπ (G.obj X) (G.obj Y) ≫ (h.tensorIso X Y).hom.1 = compTensor G X Y :=
  h.tensorπ_tensorHom X Y

/-- Under the unit comparison the tensor comparison gives the left action of `B`. -/
theorem left_unit (h : IsLaxLift G) (X : E) :
    (β_ B (G.obj X).X).hom ≫ (G.obj X).act =
      unitHom G ▷ (G.obj X).X ≫ compTensor G (𝟙_ E) X ≫ (G.map (λ_ X).hom).1 := by
  rw [unitHom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% (h.balanced (𝟙_ E) X), associator_naturality_left_assoc,
    ← whisker_exchange_assoc, compTensor_left_unitality, leftUnitor_naturality]
  simp

/-- Under the unit comparison the tensor comparison gives the right action of `B`. -/
theorem right_unit (h : IsLaxLift G) (X : E) :
    (G.obj X).act =
      (G.obj X).X ◁ unitHom G ≫ compTensor G X (𝟙_ E) ≫ (G.map (ρ_ X).hom).1 := by
  have h1 : (G.obj X).X ◁ (G.obj (𝟙_ E)).act ≫ compTensor G X (𝟙_ E) =
      (α_ (G.obj X).X (G.obj (𝟙_ E)).X B).inv ≫ compTensor G X (𝟙_ E) ▷ B ≫
        (G.obj (X ⊗ 𝟙_ E)).act := by
    rw [h.act_comparison, Iso.inv_hom_id_assoc]
  rw [unitHom]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h1, (G.map (ρ_ X).hom).2, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    compTensor_right_unitality]
  simp

/-- The monoidal structure on the functor `G`. -/
noncomputable def coreMonoidal (h : IsLaxLift G) : G.CoreMonoidal where
  εIso := h.unitIso
  μIso := h.tensorIso
  μIso_hom_natural_left {X X'} f Y := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ (G.obj X) (G.obj Y)), LocalMod.comp_val, LocalMod.comp_val,
      LocalMod.tensorπ_whiskerRight_assoc, h.tensorπ_tensorIso, h.tensorπ_tensorIso_assoc,
      compTensor_natural_left]
  μIso_hom_natural_right {Y Y'} X f := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ (G.obj X) (G.obj Y)), LocalMod.comp_val, LocalMod.comp_val,
      LocalMod.tensorπ_whiskerLeft_assoc, h.tensorπ_tensorIso, h.tensorπ_tensorIso_assoc,
      compTensor_natural_right]
  associativity X Y Z := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ (G.obj X ⊗ G.obj Y) (G.obj Z)),
      ← cancel_epi (LocalMod.tensorπ (G.obj X) (G.obj Y) ▷ (G.obj Z).X)]
    simp only [LocalMod.comp_val]
    rw [LocalMod.tensorπ_whiskerRight_assoc, h.tensorπ_tensorIso_assoc,
      ← comp_whiskerRight_assoc, h.tensorπ_tensorIso, compTensor_associativity,
      LocalMod.tensorπ_associator_assoc, LocalMod.tensorπ_whiskerLeft_assoc, h.tensorπ_tensorIso,
      ← whiskerLeft_comp_assoc, h.tensorπ_tensorIso]
  left_unitality X := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ (𝟙_ (LocalMod B)) (G.obj X)), LocalMod.tensorπ_leftUnitor]
    simp only [LocalMod.comp_val]
    rw [LocalMod.tensorπ_whiskerRight_assoc, h.tensorπ_tensorIso_assoc]
    exact h.left_unit X
  right_unitality X := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ (G.obj X) (𝟙_ (LocalMod B))), LocalMod.tensorπ_rightUnitor]
    simp only [LocalMod.comp_val]
    rw [LocalMod.tensorπ_whiskerLeft_assoc, h.tensorπ_tensorIso_assoc]
    exact h.right_unit X

/-- If the tensor comparisons are compatible with the braidings, then the monoidal structure is
braided. -/
noncomputable abbrev braided [BraidedCategory E] (h : IsLaxLift G)
    (hβ : ∀ X Y : E, compTensor G X Y ≫ (G.map (β_ X Y).hom).1 =
      (β_ (G.obj X).X (G.obj Y).X).hom ≫ compTensor G Y X) : G.Braided :=
  letI := h.coreMonoidal.toMonoidal
  { braided X Y := by
      change (h.tensorIso X Y).hom ≫ G.map (β_ X Y).hom =
        (β_ (G.obj X) (G.obj Y)).hom ≫ (h.tensorIso Y X).hom
      apply LocalMod.hom_ext
      rw [← cancel_epi (LocalMod.tensorπ (G.obj X) (G.obj Y)), LocalMod.comp_val,
        LocalMod.comp_val, h.tensorπ_tensorIso_assoc, hβ]
      exact ((congrArg (· ≫ (h.tensorIso Y X).hom.1)
        (LocalMod.tensorπ_braiding (G.obj X) (G.obj Y))).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (h.tensorπ_tensorIso Y X)))).symm.trans (Category.assoc _ _ _) }

end IsLaxLift

end Published.LocalModule
