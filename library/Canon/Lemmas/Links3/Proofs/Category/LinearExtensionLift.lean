import Canon.Other.Proofs.Category.LinearExtension.Monoidal
import Canon.Other.Proofs.Category.Ribbon.Functor

/-!
# Linear functors on a linear extension

A functor from a category `C` to a linear category extends to the linear extension of `C`.  The
extension of a ribbon functor is a ribbon functor.

## Main results

* `Published3.Links.LinearExtension.lift`: the extension.
* `Published3.Links.LinearExtension.isRibbonFunctor_lift`: extensions of ribbon functors.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v u v₁ u₁ r

noncomputable section

namespace Published3.Links.LinearExtension

open Canon Canon.LinearExtension

variable (R : Type r) [CommRing R] {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
  [Preadditive D] [Linear R D]

/-- The value of a linear combination of morphisms. -/
def mapHom (F : C ⥤ D) (X Y : LinearExtension R C) :
    (X ⟶ Y) →ₗ[R] (F.obj X.obj ⟶ F.obj Y.obj) :=
  Finsupp.linearCombination R fun g : X.obj ⟶ Y.obj => F.map g

variable {R}

/-- The value of a single morphism. -/
theorem mapHom_ofHom (F : C ⥤ D) {X Y : LinearExtension R C} (f : X.obj ⟶ Y.obj) :
    mapHom R F X Y (ofHom f) = F.map f :=
  (Finsupp.linearCombination_single R 1 f).trans (one_smul R _)

variable (R)

/-- **The linear extension of a functor** to a linear category. -/
def lift (F : C ⥤ D) : LinearExtension R C ⥤ D where
  obj X := F.obj X.obj
  map {X Y} f := mapHom R F X Y f
  map_id X := (mapHom_ofHom F (𝟙 X.obj)).trans (F.map_id _)
  map_comp {X Y Z} f g := by
    induction f using hom_induction with
    | zero => simp
    | add f f' hf hf' => simp only [Preadditive.add_comp, map_add, hf, hf']
    | smul a f =>
      induction g using hom_induction with
      | zero => simp
      | add g g' hg hg' => simp only [Preadditive.comp_add, map_add, hg, hg']
      | smul b g =>
        simp only [Linear.smul_comp, Linear.comp_smul, map_smul, ← ofHom_comp, mapHom_ofHom,
          F.map_comp]

/-- The extension is additive. -/
instance lift_additive (F : C ⥤ D) : (lift R F).Additive where
  map_add {X Y} f g := (mapHom R F X Y).map_add f g

/-- The extension is linear. -/
instance lift_linear (F : C ⥤ D) : (lift R F).Linear R where
  map_smul {X Y} f a := (mapHom R F X Y).map_smul a f

section Monoidal

variable {R} [MonoidalCategory C] [MonoidalCategory D]

section Natural

variable [MonoidalPreadditive D] [MonoidalLinear R D] (F : C ⥤ D) [F.Monoidal]
  {X Y : LinearExtension R C} (f : X ⟶ Y) (Z : LinearExtension R C)

/-- The comparison of products is natural in the first factor, for linear combinations. -/
theorem mapHom_whiskerRight (L : (X ⊗ Z ⟶ Y ⊗ Z) →ₗ[R] (F.obj (X.obj ⊗ Z.obj) ⟶
    F.obj (Y.obj ⊗ Z.obj))) (hL : ∀ g : X.obj ⊗ Z.obj ⟶ Y.obj ⊗ Z.obj, L (ofHom g) = F.map g) :
    mapHom R F X Y f ▷ F.obj Z.obj ≫ μ F Y.obj Z.obj = μ F X.obj Z.obj ≫ L (f ▷ Z) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | smul a f => simp [ofHom_whiskerRight, mapHom_ofHom, hL]

/-- The comparison of products is natural in the second factor, for linear combinations. -/
theorem mapHom_whiskerLeft (L : (Z ⊗ X ⟶ Z ⊗ Y) →ₗ[R] (F.obj (Z.obj ⊗ X.obj) ⟶
    F.obj (Z.obj ⊗ Y.obj))) (hL : ∀ g : Z.obj ⊗ X.obj ⟶ Z.obj ⊗ Y.obj, L (ofHom g) = F.map g) :
    F.obj Z.obj ◁ mapHom R F X Y f ≫ μ F Z.obj Y.obj = μ F Z.obj X.obj ≫ L (Z ◁ f) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | smul a f => simp [whiskerLeft_ofHom, mapHom_ofHom, hL]

variable (R)

/-- The extension of a monoidal functor is monoidal. -/
instance lift_monoidal : (lift R F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso F
      μIso := fun X Y => Functor.Monoidal.μIso F X.obj Y.obj
      μIso_hom_natural_left := fun f Z => mapHom_whiskerRight F f Z _ (mapHom_ofHom F)
      μIso_hom_natural_right := fun Z f => mapHom_whiskerLeft F f Z _ (mapHom_ofHom F)
      associativity := fun X Y Z =>
        (congrArg (fun m => μ F X.obj Y.obj ▷ F.obj Z.obj ≫ μ F (X.obj ⊗ Y.obj) Z.obj ≫ m)
          (mapHom_ofHom F (α_ X.obj Y.obj Z.obj).hom)).trans
            (associativity F X.obj Y.obj Z.obj)
      left_unitality := fun X => (left_unitality F X.obj).trans
        (congrArg (fun m => ε F ▷ F.obj X.obj ≫ μ F (𝟙_ C) X.obj ≫ m)
          (mapHom_ofHom F (λ_ X.obj).hom).symm)
      right_unitality := fun X => (right_unitality F X.obj).trans
        (congrArg (fun m => F.obj X.obj ◁ ε F ≫ μ F X.obj (𝟙_ C) ≫ m)
          (mapHom_ofHom F (ρ_ X.obj).hom).symm) }

end Natural

variable (R) [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D] [MonoidalPreadditive D] [MonoidalLinear R D]

/-- **The linear extension of a ribbon functor is a ribbon functor.** -/
theorem isRibbonFunctor_lift {F : C ⥤ D} [F.Monoidal] (h : IsRibbonFunctor F) :
    IsRibbonFunctor (lift R F) where
  map_braiding X Y := (congrArg (μ F X.obj Y.obj ≫ ·) (mapHom_ofHom F _)).trans
    (h.map_braiding X.obj Y.obj)
  map_twist X := (mapHom_ofHom F _).trans (h.map_twist X.obj)

end Monoidal

end Published3.Links.LinearExtension
