import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Enlarged
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Extension
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Involutive

/-!
# Diagrams on contractible partial orders

If the diagrams on contractible categories have sections, then a monotone map of contractible
partial orders induces an equivalence of the nerves of the categories of diagrams. A diagram `F` and
the constant diagram at its sections both map to the diagram of the sections of `F` above each
element.

## Main definitions

* `constDiagram P V`: the constant diagrams.
* `sectionsFunctor S hP`: the sections of diagrams.

## Main results

* `isWeakEquivalence_restrictDiagram`
-/

universe u v w

open CategoryTheory HigherCat HigherFusion

noncomputable section

namespace FurtherProofs.MultifusionClassification

section

variable {P : Type} [PartialOrder P]

/-- The elements above a given one contract. -/
theorem contracts_Ici (x : P) : Contracts (Set.Ici x) :=
  ⟨⟨x, le_rfl⟩, Zigzag.of_inv { app := fun y => homOfLE y.2 }⟩

/-- The inclusion of the elements above a given one. -/
def above (x : P) : Set.Ici x ⥤ P := (Subtype.mono_coe _).functor

/-- The elements above a greater element. -/
def aboveMap {x y : P} (h : x ⟶ y) : Set.Ici y ⥤ Set.Ici x where
  obj z := ⟨z.1, (leOfHom h).trans z.2⟩
  map f := homOfLE (leOfHom f)

variable {V : Type w} [Category.{v} V]

variable (P V) in
/-- The constant diagrams. -/
def constDiagram : V ⥤ EquivariantFunctor (trivialInvolution P) (trivialInvolution V) :=
  ObjectProperty.lift _ (Functor.const _) fun _ _ => rfl

/-- The maps from a value of a diagram to the values above it. -/
def aboveCone (F : P ⥤ V) (x : P) : (Functor.const _).obj (F.obj x) ⟶ above x ⋙ F where
  app y := F.map (homOfLE y.2)
  naturality _ _ f := (Category.id_comp _).trans (F.map_comp _ ((above x).map f))

variable {θ : IdInvolution V} (S : SmallSections.{u, v, w, 0} θ) (hP : Contracts P)

/-- The sections of diagrams. -/
def sectionsFunctor : EquivariantFunctor (trivialInvolution P) (trivialInvolution V) ⥤ V where
  obj F := S.obj hP F.obj
  map {F G} t := S.map hP hP (𝟭 P) t.hom
  map_id F := S.map_id hP F.obj
  map_comp s t := (S.map_congr _ _ (r' := 𝟭 P ⋙ 𝟭 P) rfl fun q => by
    change s.hom.app q ≫ t.hom.app q = 𝟙 _ ≫ 𝟙 _ ≫ s.hom.app q ≫ t.hom.app q
    simp).trans (S.map_comp _ _ _ _ _ _ _).symm

/-- The sections of a diagram above each element. -/
def sectionsAbove (F : P ⥤ V) : P ⥤ V where
  obj x := S.obj (contracts_Ici x) (above x ⋙ F)
  map {x y} h := S.map _ _ (aboveMap h) (𝟙 (above y ⋙ F))
  map_id x := S.map_id (contracts_Ici x) (above x ⋙ F)
  map_comp {x y z} f g := (S.map_congr _ _ (r' := aboveMap g ⋙ aboveMap f) rfl fun q => by
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp).trans (S.map_comp _ _ _ _ _ _ _).symm

/-- The sections above each element, as a functor of the diagram. -/
def aboveFunctor : EquivariantFunctor (trivialInvolution P) (trivialInvolution V) ⥤
    EquivariantFunctor (trivialInvolution P) (trivialInvolution V) where
  obj F := ⟨sectionsAbove S F.obj, (sectionsAbove S F.obj).map_id⟩
  map {F G} t := ObjectProperty.homMk
    { app := fun x => S.map _ _ (𝟭 (Set.Ici x)) (Functor.whiskerLeft (above x) t.hom)
      naturality := fun x y f => (S.map_comp _ _ _ _ _ _ _).trans ((S.map_congr _ _
        (show 𝟭 _ ⋙ aboveMap f = aboveMap f ⋙ 𝟭 _ from rfl) fun q => by
          change 𝟙 _ ≫ 𝟙 _ ≫ t.hom.app _ = 𝟙 _ ≫ 𝟙 _ ≫ t.hom.app _ ≫ 𝟙 _
          simp).trans (S.map_comp _ _ _ _ _ _ _).symm) }
  map_id F := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => S.map_id _ _))
  map_comp s t := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
    (S.map_congr _ _ (r' := 𝟭 _ ⋙ 𝟭 (Set.Ici x)) rfl fun q => by
      change s.hom.app _ ≫ t.hom.app _ = 𝟙 _ ≫ 𝟙 _ ≫ s.hom.app _ ≫ t.hom.app _
      simp).trans (S.map_comp _ _ _ _ _ _ _).symm))

/-- Sections are restricted to the elements above each one. -/
def restrictAbove : sectionsFunctor S hP ⋙ constDiagram P V ⟶ aboveFunctor S where
  app F := ObjectProperty.homMk
    { app := fun x => S.map hP (contracts_Ici x) (above x) (𝟙 (above x ⋙ F.obj))
      naturality := fun x y f => (Category.id_comp _).trans ((S.map_congr _ _
        (r' := aboveMap f ⋙ above x) rfl fun q => by
          change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
          simp).trans (S.map_comp _ _ _ _ _ _ _).symm) }
  naturality F G t := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
    (S.map_comp _ _ _ _ _ _ _).trans ((S.map_congr _ _
      (show above x ⋙ 𝟭 P = 𝟭 _ ⋙ above x from rfl) fun q => by
        change 𝟙 _ ≫ t.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ t.hom.app _
        simp).trans (S.map_comp _ _ _ _ _ _ _).symm)))

/-- The values of a diagram map to the sections above each element. -/
def constAbove :
    𝟭 (EquivariantFunctor (trivialInvolution P) (trivialInvolution V)) ⟶ aboveFunctor S where
  app F := ObjectProperty.homMk
    { app := fun x => S.const (contracts_Ici x) (aboveCone F.obj x)
      naturality := fun x y f => (S.comp_const _ _ _).trans ((congrArg (S.const _)
        (NatTrans.ext (funext fun _ => (F.obj.map_comp f _).symm.trans
          (Category.comp_id _).symm))).trans (S.const_map (contracts_Ici x) (contracts_Ici y)
            (aboveCone F.obj x) (aboveMap f) (𝟙 _)).symm) }
  naturality F _ t := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
    (S.comp_const _ _ _).trans ((congrArg (S.const _)
      (NatTrans.ext (funext fun _ => (t.hom.naturality _).symm))).trans
        (S.const_map (contracts_Ici x) (contracts_Ici x) (aboveCone F.obj x) (𝟭 _)
          (Functor.whiskerLeft (above x) t.hom)).symm)))

/-- The constant diagrams at the sections are homotopic to the diagrams. -/
theorem homotopyClass_constDiagram :
    HomotopyClass.mk (nerveMap (sectionsFunctor S hP ⋙ constDiagram P V)) =
      HomotopyClass.mk (𝟙 _) :=
  (homotopyClass_nerveMap_eq (restrictAbove S hP)).trans
    (homotopyClass_nerveMap_eq (constAbove S)).symm

end

variable {P P' : Type} [PartialOrder P] [PartialOrder P'] (l : P' ⥤ P) {V : Type w}
  [Category.{v} V] {θ : IdInvolution V}

variable (V) in
/-- Restriction of diagrams. -/
abbrev restrictDiagram : EquivariantFunctor (trivialInvolution P) (trivialInvolution V) ⥤
    EquivariantFunctor (trivialInvolution P') (trivialInvolution V) :=
  EquivariantFunctor.restrict l (trivialInvolution V) l.map_id

/-- Sections are restricted along functors. -/
def restrictSections (S : SmallSections.{u, v, w, 0} θ) (hP : Contracts P) (hP' : Contracts P') :
    sectionsFunctor S hP ⟶ restrictDiagram l V ⋙ sectionsFunctor S hP' where
  app F := S.map hP hP' l (𝟙 (l ⋙ F.obj))
  naturality F G t := (S.map_comp _ _ _ _ _ _ _).trans ((S.map_congr _ _
    (show l ⋙ 𝟭 P = 𝟭 _ ⋙ l from rfl) fun q => by
      change 𝟙 _ ≫ t.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ t.hom.app _
      simp).trans (S.map_comp _ _ _ _ _ _ _).symm)

/-- Restriction of diagrams on contractible partial orders is an equivalence of nerves. -/
theorem isWeakEquivalence_restrictDiagram (S : Sections.{u} θ) (hP : Contracts P)
    (hP' : Contracts P') : IsWeakEquivalence (nerveMap (restrictDiagram l V)) := by
  obtain ⟨S⟩ := nonempty_smallSections.{u, v, w, 0} S
  exact isWeakEquivalence_of_homotopyInverse _
    (nerveMap (sectionsFunctor S hP' ⋙ constDiagram P V))
    ((homotopyClass_nerveMap_eq (Functor.whiskerRight (restrictSections l S hP hP')
      (constDiagram P V))).symm.trans (homotopyClass_constDiagram S hP))
    (homotopyClass_constDiagram S hP')

end FurtherProofs.MultifusionClassification
