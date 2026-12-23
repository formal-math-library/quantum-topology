import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Contractible

/-!
# Sections of contractible diagrams in any universe

## Main definitions

* `FurtherProofs.MultifusionClassification.SmallSections θ`: sections of the diagrams on
  contractible categories in any universe that are small and locally small.
-/

universe u v w p

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- *Sections* of the diagrams on contractible categories that are small and locally small for a
given universe: the same as `Sections`, for categories of other universes. -/
structure SmallSections {V : Type w} [Category.{v} V] (θ : IdInvolution V) where
  /-- The object of sections. -/
  obj {P : Type p} [SmallCategory P] [Small.{u} P] [LocallySmall.{u} P] (hP : Contracts P)
    (F : P ⥤ V) : V
  /-- Sections are restricted along functors and mapped along natural transformations. -/
  map {P Q : Type p} [SmallCategory P] [SmallCategory Q] [Small.{u} P] [LocallySmall.{u} P]
    [Small.{u} Q] [LocallySmall.{u} Q] (hP : Contracts P) (hQ : Contracts Q) {F : P ⥤ V}
    {G : Q ⥤ V} (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : obj hP F ⟶ obj hQ G
  /-- A cone gives constant sections. -/
  const {P : Type p} [SmallCategory P] [Small.{u} P] [LocallySmall.{u} P] (hP : Contracts P)
    {F : P ⥤ V} {X : V} (c : (Functor.const P).obj X ⟶ F) : X ⟶ obj hP F
  map_id {P : Type p} [SmallCategory P] [Small.{u} P] [LocallySmall.{u} P] (hP : Contracts P)
    (F : P ⥤ V) : map hP hP (𝟭 P) F.leftUnitor.hom = 𝟙 (obj hP F)
  map_comp {P Q R : Type p} [SmallCategory P] [SmallCategory Q] [SmallCategory R] [Small.{u} P]
    [LocallySmall.{u} P] [Small.{u} Q] [LocallySmall.{u} Q] [Small.{u} R] [LocallySmall.{u} R]
    (hP : Contracts P) (hQ : Contracts Q) (hR : Contracts R) {F : P ⥤ V} {G : Q ⥤ V} {H : R ⥤ V}
    (r : Q ⥤ P) (η : r ⋙ F ⟶ G) (s : R ⥤ Q) (ζ : s ⋙ G ⟶ H) :
    map hP hQ r η ≫ map hQ hR s ζ =
      map hP hR (s ⋙ r) ((Functor.associator s r F).hom ≫ Functor.whiskerLeft s η ≫ ζ)
  comp_const {P : Type p} [SmallCategory P] [Small.{u} P] [LocallySmall.{u} P] (hP : Contracts P)
    {F : P ⥤ V} {X Y : V} (f : Y ⟶ X) (c : (Functor.const P).obj X ⟶ F) :
    f ≫ const hP c = const hP ((Functor.const P).map f ≫ c)
  const_map {P Q : Type p} [SmallCategory P] [SmallCategory Q] [Small.{u} P] [LocallySmall.{u} P]
    [Small.{u} Q] [LocallySmall.{u} Q] (hP : Contracts P) (hQ : Contracts Q) {F : P ⥤ V}
    {G : Q ⥤ V} {X : V} (c : (Functor.const P).obj X ⟶ F) (r : Q ⥤ P) (η : r ⋙ F ⟶ G) :
    const hP c ≫ map hP hQ r η = const hQ (Functor.whiskerLeft r c ≫ η)
  /-- The involution acts on sections by its action on the values. -/
  map_onFunctor {P : Type p} [SmallCategory P] [Small.{u} P] [LocallySmall.{u} P]
    (hP : Contracts P) (F : P ⥤ V) :
    map hP hP (𝟭 P) (F.leftUnitor.hom ≫ onFunctor θ F) = θ.app (obj hP F)

end FurtherProofs.MultifusionClassification
