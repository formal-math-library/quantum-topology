import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Evaluation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.OfFunctor

/-!
# The linear Gray category of coherent sections of a functor

## Main definitions

* `sectionsCat F hF`: the linear Gray category of coherent sections of a functor `F` to linear Gray
  categories;
* `sectionsMap r η`: the strict functor of a natural transformation from a restriction;
* `sectionsConst c`: the strict functor to constant coherent sections of a cone;
* `sectionsValue F hF p`: the value at an object.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open GrayCategories (GrayBox toBox functor_ext functorOfBox)

variable {k : Type w} [Field k] {ι : Type} {P Q R : Type u} [SmallCategory P] [SmallCategory Q]
  [SmallCategory R] [Finite (ConnectedComponents P)] [Finite (ConnectedComponents Q)]
  [Finite (ConnectedComponents R)] {F : P ⥤ LinearGrayCat.{w, u} k ι}
  {G : Q ⥤ LinearGrayCat.{w, u} k ι} {H : R ⥤ LinearGrayCat.{w, u} k ι}
  (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).hom i j),
    (((F.map u).fn i j).map x y).Faithful)
  (hG : ∀ {p q : Q} (u : p ⟶ q) (i j : ι) (x y : (G.obj p).hom i j),
    (((G.map u).fn i j).map x y).Faithful)
  (hH : ∀ {p q : R} (u : p ⟶ q) (i j : ι) (x y : (H.obj p).hom i j),
    (((H.map u).fn i j).map x y).Faithful)

/-- The linear Gray category of coherent sections of a functor. -/
def sectionsCat : LinearGrayCat.{w, u} k ι := (GrayDiagram.ofFunctor F hF).sections.toGrayCat

/-- The strict functor of a natural transformation from a restriction. -/
def sectionsMap (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : sectionsCat hF ⟶ sectionsCat hG :=
  (GrayDiagram.ofNatTrans hF hG r η).push.toFunctor

/-- The strict functor to constant coherent sections of a cone. -/
def sectionsConst {X : LinearGrayCat.{w, u} k ι} (c : (Functor.const P).obj X ⟶ F) :
    X ⟶ sectionsCat hF :=
  functorOfBox (GrayDiagram.ofCone hF c).const

/-- The value of coherent sections at an object. -/
def sectionsValue (p : P) : sectionsCat hF ⟶ F.obj p :=
  functorToBox ((GrayDiagram.ofFunctor F hF).evaluation p)

theorem sectionsMap_id : sectionsMap hF hF (𝟭 P) F.leftUnitor.hom = 𝟙 (sectionsCat hF) :=
  functor_ext fun η => TwoDiagram.cell_pushFun_id _ (fun _ _ _ _ _ _ => rfl) η

theorem sectionsMap_comp (r : Q ⥤ P) (η : r ⋙ F ⟶ G) (s : R ⥤ Q) (ζ : s ⋙ G ⟶ H) :
    sectionsMap hF hG r η ≫ sectionsMap hG hH s ζ = sectionsMap hF hH (s ⋙ r)
      ((Functor.associator s r F).hom ≫ Functor.whiskerLeft s η ≫ ζ) :=
  functor_ext fun θ => (TwoDiagram.cell_pushFun_comp _ _ _ (fun _ _ _ _ _ _ => rfl) θ).symm

theorem comp_sectionsConst {X Y : LinearGrayCat.{w, u} k ι} (Φ : Y ⟶ X)
    (c : (Functor.const P).obj X ⟶ F) :
    Φ ≫ sectionsConst hF c = sectionsConst hF ((Functor.const P).map Φ ≫ c) :=
  functor_ext fun {i j _ _ _ _} θ =>
    (TwoDiagram.cell_constFun_comp (LinearGrayCat.Functor.fn Φ i j) _ _
      (fun _ _ _ _ _ _ => rfl) θ).symm

theorem sectionsConst_map {X : LinearGrayCat.{w, u} k ι} (c : (Functor.const P).obj X ⟶ F)
    (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : sectionsConst hF c ≫ sectionsMap hF hG r η =
      sectionsConst hG (Functor.whiskerLeft r c ≫ η) :=
  functor_ext fun θ => (TwoDiagram.cell_constFun_push _ _ _ (fun _ _ _ _ _ _ => rfl) θ).symm

theorem sectionsMap_value (r : Q ⥤ P) (η : r ⋙ F ⟶ G) (q : Q) :
    sectionsMap hF hG r η ≫ sectionsValue hG q = sectionsValue hF (r.obj q) ≫ η.app q :=
  functor_ext fun _ => rfl

theorem sectionsConst_value {X : LinearGrayCat.{w, u} k ι} (c : (Functor.const P).obj X ⟶ F)
    (p : P) : sectionsConst hF c ≫ sectionsValue hF p = c.app p :=
  functor_ext fun _ => rfl

end FurtherProofs.CoherentSections
