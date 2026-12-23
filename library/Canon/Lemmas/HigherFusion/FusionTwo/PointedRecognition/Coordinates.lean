/-
Linear bicategories whose objects are sums of a simple family, in coordinates.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ShapeLift

/-!
# Coordinates on a linear bicategory

Let every object of a linear bicategory be a finite sum of members of a simple family. Chosen
summands give the objects coordinates, and these form a pseudofunctor to graded 2-vector spaces. It
is an equivalence of linear 2-categories when every finite sum of members exists.

## Main definitions and results

* `HigherFusion.Chart.Cell.ofHom`: the cell over a 2-morphism.
* `HigherFusion.chartFunctor`: the chosen charts, as a pseudofunctor.
* `HigherFusion.isLinearBiequivalence_coordinates`: the coordinates are an equivalence.
-/

universe z w v u w₁ v₁ u₁

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {k : Type z} [Field k] {G : Type} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {X : G → D}

namespace Chart

section

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The isomorphism of functors of an isomorphism of lifts. -/
@[implicit_reducible]
def shapeIso {A B : Chart k X} {p q : A ⟶ B} (e : p ≅ q) : p.shape ≅ q.shape :=
  ⟨Cell.shape e.hom, Cell.shape e.inv, congrArg Cell.shape e.hom_inv_id,
    congrArg Cell.shape e.inv_hom_id⟩

/-- The shapes and functors of a pseudofunctor to charts. -/
@[implicit_reducible]
def projectShape (s : C ⥤ᵖ Chart k X) : C ⥤ᵖ GradedTwoVect k G where
  obj a := (s.obj a).shape
  map f := (s.map f).shape
  map₂ η := Cell.shape (s.map₂ η)
  map₂_id f := congrArg Cell.shape (s.map₂_id f)
  map₂_comp η θ := congrArg Cell.shape (s.map₂_comp η θ)
  mapId a := shapeIso (s.mapId a)
  mapComp f g := shapeIso (s.mapComp f g)
  map₂_whisker_left f _ _ η := congrArg Cell.shape (s.map₂_whisker_left f η)
  map₂_whisker_right η h := congrArg Cell.shape (s.map₂_whisker_right η h)
  map₂_associator f g h := congrArg Cell.shape (s.map₂_associator f g h)
  map₂_left_unitor f := congrArg Cell.shape (s.map₂_left_unitor f)
  map₂_right_unitor f := congrArg Cell.shape (s.map₂_right_unitor f)

end

variable [LocallyLinear k D] (hX : IsSimpleFamily k X)
include hX

/-- Every 1-morphism between the objects of two charts lies over a functor of their shapes. -/
theorem exists_liftOver (A B : Chart k X) (f : A.obj ⟶ B.obj) :
    ∃ φ : A.shape ⟶ B.shape, Nonempty (LiftOver f φ) := by
  obtain ⟨p, rfl⟩ := exists_lift f hX
  exact ⟨p.shape, ⟨liftOver p⟩⟩

/-- A lift with a given 1-morphism on the nose. -/
@[implicit_reducible]
def homLift (A B : Chart k X) (f : A.obj ⟶ B.obj) : A ⟶ B :=
  (exists_liftOver hX A B f).choose_spec.some.lift

variable {A B : Chart k X}

/-- The cell with a given 2-morphism. -/
@[implicit_reducible]
def Cell.ofHom (p q : A ⟶ B) (η : p.hom ⟶ q.hom) : p ⟶ q :=
  ⟨η, (Cell.exists_of_hom hX p q η).choose.shape, fun g u => by
    have h := (Cell.exists_of_hom hX p q η).choose.over g u
    rwa [(Cell.exists_of_hom hX p q η).choose_spec] at h⟩

/-- The isomorphism of lifts with a given isomorphism of 1-morphisms. -/
@[implicit_reducible]
def Cell.isoOfHom (p q : A ⟶ B) (η : p.hom ≅ q.hom) : p ≅ q where
  hom := Cell.ofHom hX p q η.hom
  inv := Cell.ofHom hX q p η.inv
  hom_inv_id := Cell.ext_hom hX η.hom_inv_id
  inv_hom_id := Cell.ext_hom hX η.inv_hom_id

end Chart

variable [LocallyLinear k D] (hX : IsSimpleFamily k X)
  (c : ∀ a : D, Σ A : GradedTwoVect k G, Legs X A a)

/-- The chart of an object with chosen legs. -/
@[implicit_reducible]
def chartAt (a : D) : Chart k X := ⟨(c a).1, a, (c a).2⟩

/-- The chosen charts, as a pseudofunctor. -/
@[implicit_reducible]
def chartFunctor : D ⥤ᵖ Chart k X where
  obj a := chartAt c a
  map {a b} f := Chart.homLift hX (chartAt c a) (chartAt c b) f
  map₂ η := Chart.Cell.ofHom hX _ _ η
  map₂_id _ := Chart.Cell.ext_hom hX rfl
  map₂_comp _ _ := Chart.Cell.ext_hom hX rfl
  mapId a := Chart.Cell.isoOfHom hX _ _ (Iso.refl (𝟙 a))
  mapComp f g := Chart.Cell.isoOfHom hX _ _ (Iso.refl (f ≫ g))
  map₂_whisker_left f _ _ η := Chart.Cell.ext_hom hX
    ((Pseudofunctor.id D).map₂_whisker_left f η)
  map₂_whisker_right η h := Chart.Cell.ext_hom hX
    ((Pseudofunctor.id D).map₂_whisker_right η h)
  map₂_associator f g h := Chart.Cell.ext_hom hX
    ((Pseudofunctor.id D).map₂_associator f g h)
  map₂_left_unitor f := Chart.Cell.ext_hom hX
    ((Pseudofunctor.id D).map₂_left_unitor f)
  map₂_right_unitor f := Chart.Cell.ext_hom hX
    ((Pseudofunctor.id D).map₂_right_unitor f)

namespace Chart

include hX in
/-- The natural transformation of a sum of 2-morphisms is the sum of theirs. -/
theorem Cell.ofHom_add {A B : Chart k X} (p q : A ⟶ B) (η η' : p.hom ⟶ q.hom) :
    Cell.shape (Cell.ofHom hX p q (η + η')) =
      Cell.shape (Cell.ofHom hX p q η) + Cell.shape (Cell.ofHom hX p q η') :=
  congrArg Cell.shape <| Cell.ext_hom hX (η := Cell.ofHom hX p q (η + η')) (θ :=
    ⟨η + η', Cell.shape (Cell.ofHom hX p q η) + Cell.shape (Cell.ofHom hX p q η'), fun g u => by
    rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_add (k := k),
      Preadditive.add_comp, Functor.map_add, Preadditive.comp_add]
    exact congrArg₂ (· + ·) ((Cell.ofHom hX p q η).over g u)
      ((Cell.ofHom hX p q η').over g u)⟩) rfl

include hX in
/-- The natural transformation of a multiple of a 2-morphism is that multiple of its own. -/
theorem Cell.ofHom_smul {A B : Chart k X} (p q : A ⟶ B) (r : k) (η : p.hom ⟶ q.hom) :
    Cell.shape (Cell.ofHom hX p q (r • η)) = r • Cell.shape (Cell.ofHom hX p q η) :=
  congrArg Cell.shape <| Cell.ext_hom hX (η := Cell.ofHom hX p q (r • η)) (θ :=
    ⟨r • η, r • Cell.shape (Cell.ofHom hX p q η), fun g u => by
    rw [LocallyLinear.whiskerLeft_smul (k := k), LocallyLinear.whiskerLeft_smul (k := k),
      Linear.smul_comp]
    rw [Functor.map_smul, Linear.comp_smul]
    exact congrArg (r • ·) ((Cell.ofHom hX p q η).over g u)⟩) rfl

end Chart

/-- **Coordinates are an equivalence** when every sum of members exists. -/
theorem isLinearBiequivalence_coordinates
    (hs : ∀ A : GradedTwoVect k G, ∃ a : D, Nonempty (Legs X A a)) :
    IsLinearBiequivalence k (Chart.projectShape (chartFunctor hX c)) where
  isLinear :=
    { additive := fun a b => ⟨fun {f g η η'} => Chart.Cell.ofHom_add hX
        ((chartFunctor hX c).map f) ((chartFunctor hX c).map g) η η'⟩
      linear := fun a b => ⟨fun {f g} η r => Chart.Cell.ofHom_smul hX
        ((chartFunctor hX c).map f) ((chartFunctor hX c).map g) r η⟩ }
  isEquivalence := by
    refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ (fun A => ?_) fun a b => ?_
    · obtain ⟨a, ⟨L⟩⟩ := hs A
      let p := Chart.homLift hX (chartAt c a) ⟨A, a, L⟩ (𝟙 a)
      let q := Chart.homLift hX ⟨A, a, L⟩ (chartAt c a) (𝟙 a)
      exact ⟨a, p.shape, q.shape,
        ⟨Chart.shapeIso (Chart.Cell.isoOfHom hX (𝟙 (chartAt c a)) (p ≫ q) (λ_ _).symm)⟩,
        ⟨Chart.shapeIso (Chart.Cell.isoOfHom hX (q ≫ p) (𝟙 (⟨A, a, L⟩ : Chart k X)) (λ_ _))⟩⟩
    · exact
        { faithful := ⟨fun {f g η θ} h => congrArg Chart.Cell.hom
            (Chart.Cell.ext_shape (η := (chartFunctor hX c).map₂ η)
              (θ := (chartFunctor hX c).map₂ θ) h)⟩
          full := ⟨fun {f g} ξ => by
            obtain ⟨θ, hθ⟩ := Chart.Cell.exists_of_shape hX
              ((chartFunctor hX c).map f) ((chartFunctor hX c).map g) ξ
            exact ⟨θ.hom, (congrArg Chart.Cell.shape (Chart.Cell.ext_hom hX
              (η := (chartFunctor hX c).map₂ θ.hom) (θ := θ) rfl)).trans hθ⟩⟩
          essSurj := ⟨fun φ => by
            obtain ⟨p, rfl⟩ := Chart.exists_lift_shape (chartAt c a) (chartAt c b) φ
            exact ⟨p.hom, ⟨Chart.shapeIso (Chart.Cell.isoOfHom hX
              ((chartFunctor hX c).map p.hom) p (Iso.refl p.hom))⟩⟩⟩ }

end HigherFusion
