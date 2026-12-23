import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contracts

/-!
# Sections of contractible diagrams

Multifusion 2-categories do not have limits, but every diagram of them on a contractible small
category has an object of coherent sections. This file defines what is used of it.

## Main definitions

* `FurtherProofs.MultifusionClassification.Sections θ`: sections of the diagrams on contractible
  small categories, on whose values an involution acts.
-/

universe u v w

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- An involution of the identity functor acts on the functors to the category. -/
def onFunctor {C : Type u} [Category.{v} C] (θ : IdInvolution C) {P : Type*} [Category* P]
    (F : P ⥤ C) : F ⟶ F where
  app p := θ.app (F.obj p)
  naturality _ _ f := θ.naturality (F.map f)

/-- *Sections* of the diagrams on contractible small categories: an object for every diagram,
functorial in the diagram and its index, and a morphism to it for every cone. -/
structure Sections {V : Type w} [Category.{v} V] (θ : IdInvolution V) where
  /-- The object of sections. -/
  obj {P : Type u} [SmallCategory P] (hP : Contracts P) (F : P ⥤ V) : V
  /-- Sections are restricted along functors and mapped along natural transformations. -/
  map {P Q : Type u} [SmallCategory P] [SmallCategory Q] (hP : Contracts P) (hQ : Contracts Q)
    {F : P ⥤ V} {G : Q ⥤ V} (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : obj hP F ⟶ obj hQ G
  /-- A cone gives constant sections. -/
  const {P : Type u} [SmallCategory P] (hP : Contracts P) {F : P ⥤ V} {X : V}
    (c : (Functor.const P).obj X ⟶ F) : X ⟶ obj hP F
  map_id {P : Type u} [SmallCategory P] (hP : Contracts P) (F : P ⥤ V) :
    map hP hP (𝟭 P) F.leftUnitor.hom = 𝟙 (obj hP F)
  map_comp {P Q R : Type u} [SmallCategory P] [SmallCategory Q] [SmallCategory R]
    (hP : Contracts P) (hQ : Contracts Q) (hR : Contracts R) {F : P ⥤ V} {G : Q ⥤ V} {H : R ⥤ V}
    (r : Q ⥤ P) (η : r ⋙ F ⟶ G) (s : R ⥤ Q) (ζ : s ⋙ G ⟶ H) :
    map hP hQ r η ≫ map hQ hR s ζ =
      map hP hR (s ⋙ r) ((Functor.associator s r F).hom ≫ Functor.whiskerLeft s η ≫ ζ)
  comp_const {P : Type u} [SmallCategory P] (hP : Contracts P) {F : P ⥤ V} {X Y : V}
    (f : Y ⟶ X) (c : (Functor.const P).obj X ⟶ F) :
    f ≫ const hP c = const hP ((Functor.const P).map f ≫ c)
  const_map {P Q : Type u} [SmallCategory P] [SmallCategory Q] (hP : Contracts P)
    (hQ : Contracts Q) {F : P ⥤ V} {G : Q ⥤ V} {X : V} (c : (Functor.const P).obj X ⟶ F)
    (r : Q ⥤ P) (η : r ⋙ F ⟶ G) :
    const hP c ≫ map hP hQ r η = const hQ (Functor.whiskerLeft r c ≫ η)
  /-- The involution acts on sections by its action on the values. -/
  map_onFunctor {P : Type u} [SmallCategory P] (hP : Contracts P) (F : P ⥤ V) :
    map hP hP (𝟭 P) (F.leftUnitor.hom ≫ onFunctor θ F) = θ.app (obj hP F)

end FurtherProofs.MultifusionClassification
