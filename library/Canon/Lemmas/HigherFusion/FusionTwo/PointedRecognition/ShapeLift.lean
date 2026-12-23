/-
Lifts of functors between shapes and the pseudofunctor of charts of given shapes.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ChartUnit
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Members
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Gauge

/-!
# Lifts of functors between shapes

Every functor between the shapes of two charts is the functor of a lift, as a 1-morphism out of
an object with legs can be prescribed on the legs. So the charts of given shapes form a
pseudofunctor from graded 2-vector spaces, and any pseudofunctor to charts gives one to the
bicategory.

## Main definitions and results

* `HigherFusion.Chart.exists_lift_shape`: the lift of a functor.
* `HigherFusion.Chart.projectFunctor`: the pseudofunctor of objects and 1-morphisms.
* `HigherFusion.Chart.shapeFunctor`: the pseudofunctor of charts of given shapes.
* `HigherFusion.IsSimpleGroup.shapeFunctor`: the same for a group of simple objects.
-/

universe z w w' v u w₁ v₁ u₁

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

namespace Chart

variable {k : Type z} [Field k] {G : Type} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {X : G → D}

/-- The biproduct of a family with one nonzero member is that member. -/
theorem nonempty_iso_biproduct {C : Type*} [Category C] [Preadditive C] {J : Type*}
    [Fintype J] (F : J → C) [HasBiproduct F] (y : J) (h : ∀ x, x ≠ y → IsZero (F x)) :
    Nonempty (⨁ F ≅ F y) := by
  refine ⟨⟨biproduct.π F y, biproduct.ι F y, biproduct.hom_ext' _ _ fun j => ?_,
    biproduct.ι_π_self F y⟩⟩
  by_cases hj : j = y
  · subst hj
    simp
  · exact (h j hj).eq_of_src _ _

/-- Every functor between the shapes of two charts has a lift. -/
theorem exists_lift_shape (A B : Chart k X) (φ : A.shape ⟶ B.shape) :
    ∃ p : A ⟶ B, p.shape = φ := by
  let w := fun x => (B.eval _).obj (single (pointPlace (A := A.shape) x rfl) ≫ φ)
  refine ⟨liftOfLegs (⨁ fun x => A.legs.proj x ≫ w x) φ fun y => ?_, rfl⟩
  have := precomp_additive k B.obj (A.legs.leg y)
  obtain ⟨i⟩ := nonempty_iso_biproduct
    (fun x => A.legs.leg y ≫ A.legs.proj x ≫ w x) y
    fun x hx => (isZero_comp_left k (A.legs.orth y x (Ne.symm hx)) (w x)).of_iso
      (α_ _ _ _).symm
  exact ⟨(precomp B.obj (A.legs.leg y)).mapBiproduct _ ≪≫ i ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (A.legs.unit y).some _ ≪≫ λ_ _⟩

/-- A chosen lift of a functor between shapes. -/
def shapeLiftOver (A B : Chart k X) (φ : A.shape ⟶ B.shape) :
    LiftOver (exists_lift_shape A B φ).choose.hom φ :=
  (liftOver (exists_lift_shape A B φ).choose).twist (eqToIso (exists_lift_shape A B φ).choose_spec)

/-- The chosen lift of a functor between shapes, with that functor on the nose. -/
@[implicit_reducible]
def shapeLift (A B : Chart k X) (φ : A.shape ⟶ B.shape) : A ⟶ B :=
  (shapeLiftOver A B φ).lift

/-- The chosen lift of an identity is an equivalence. -/
theorem isEquivalence_shapeLift (hX : IsSimpleFamily k X) {A B : Chart k X} {φ : A.shape ⟶ B.shape}
    {ψ : B.shape ⟶ A.shape} (η : 𝟙 A.shape ≅ φ ≫ ψ) (ε : ψ ≫ φ ≅ 𝟙 B.shape) :
    Bicategory.IsEquivalence (shapeLift A B φ).hom := by
  let e := Cell.isoOfShape hX (𝟙 A) (shapeLift A B φ ≫ shapeLift B A ψ) η
  let e' := Cell.isoOfShape hX (shapeLift B A ψ ≫ shapeLift A B φ) (𝟙 B) ε
  exact ⟨(shapeLift B A ψ).hom,
    ⟨⟨Cell.hom e.hom, Cell.hom e.inv, congrArg Cell.hom e.hom_inv_id,
      congrArg Cell.hom e.inv_hom_id⟩⟩,
    ⟨⟨Cell.hom e'.hom, Cell.hom e'.inv, congrArg Cell.hom e'.hom_inv_id,
      congrArg Cell.hom e'.inv_hom_id⟩⟩⟩

/-- The isomorphism of 1-morphisms of an isomorphism of lifts. -/
@[implicit_reducible]
def homIso {A B : Chart k X} {p q : A ⟶ B} (e : p ≅ q) : p.hom ≅ q.hom :=
  ⟨Cell.hom e.hom, Cell.hom e.inv, congrArg Cell.hom e.hom_inv_id,
    congrArg Cell.hom e.inv_hom_id⟩

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The objects and 1-morphisms of a pseudofunctor to charts. -/
@[implicit_reducible]
def projectFunctor (s : C ⥤ᵖ Chart k X) : C ⥤ᵖ D where
  obj a := (s.obj a).obj
  map f := (s.map f).hom
  map₂ η := Cell.hom (s.map₂ η)
  map₂_id f := congrArg Cell.hom (s.map₂_id f)
  map₂_comp η θ := congrArg Cell.hom (s.map₂_comp η θ)
  mapId a := homIso (s.mapId a)
  mapComp f g := homIso (s.mapComp f g)
  map₂_whisker_left f _ _ η := congrArg Cell.hom (s.map₂_whisker_left f η)
  map₂_whisker_right η h := congrArg Cell.hom (s.map₂_whisker_right η h)
  map₂_associator f g h := congrArg Cell.hom (s.map₂_associator f g h)
  map₂_left_unitor f := congrArg Cell.hom (s.map₂_left_unitor f)
  map₂_right_unitor f := congrArg Cell.hom (s.map₂_right_unitor f)

/-- The charts of given shapes, as a pseudofunctor, for an object with legs over every shape. -/
@[implicit_reducible]
def shapeFunctor (hX : IsSimpleFamily k X) {o : GradedTwoVect k G → D}
    (L : ∀ A, Legs X A (o A)) : GradedTwoVect k G ⥤ᵖ Chart k X where
  obj A := ⟨A, o A, L A⟩
  map {A B} f := shapeLift ⟨A, o A, L A⟩ ⟨B, o B, L B⟩ f
  map₂ η := Cell.ofShape hX _ _ η
  map₂_id _ := Cell.ext_shape rfl
  map₂_comp _ _ := Cell.ext_shape rfl
  mapId A := Cell.isoOfShape hX _ _ (Iso.refl (𝟙 A))
  mapComp f g := Cell.isoOfShape hX _ _ (Iso.refl (f ≫ g))
  map₂_whisker_left f _ _ η := Cell.ext_shape
    ((Pseudofunctor.id (GradedTwoVect k G)).map₂_whisker_left f η)
  map₂_whisker_right η h := Cell.ext_shape
    ((Pseudofunctor.id (GradedTwoVect k G)).map₂_whisker_right η h)
  map₂_associator f g h := Cell.ext_shape
    ((Pseudofunctor.id (GradedTwoVect k G)).map₂_associator f g h)
  map₂_left_unitor f := Cell.ext_shape
    ((Pseudofunctor.id (GradedTwoVect k G)).map₂_left_unitor f)
  map₂_right_unitor f := Cell.ext_shape
    ((Pseudofunctor.id (GradedTwoVect k G)).map₂_right_unitor f)

end Chart

namespace IsSimpleGroup

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {MD : MonoidalBicategory D}
  {G : Type} [Group G] {X : G → D} (hS : IsSimpleGroup k MD X)

/-- The charts of given shapes, as a pseudofunctor. -/
@[implicit_reducible]
def shapeFunctor : GradedTwoVect k G ⥤ᵖ Chart k X :=
  Chart.shapeFunctor hS.isSimpleFamily fun A => (hS.shapeChart A).legs

end IsSimpleGroup

end HigherFusion

end
