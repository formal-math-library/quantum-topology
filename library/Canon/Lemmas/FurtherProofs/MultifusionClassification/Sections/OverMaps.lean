import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.OverLift

/-!
# Coherent sections of functors to linear Gray categories over `E` are functorial

## Main definitions

* `overMap hF hG r η`: the morphism over `E` of a natural transformation from a restriction;
* `overConst hF c`: the morphism over `E` to constant coherent sections of a cone.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {P Q R : Type u} [SmallCategory P]
  [SmallCategory Q] [SmallCategory R] [Finite (ConnectedComponents P)]
  [Finite (ConnectedComponents Q)] [Finite (ConnectedComponents R)]
  {F : P ⥤ CentralCat.{w, u} k ι E} {G : Q ⥤ CentralCat.{w, u} k ι E}
  {H : R ⥤ CentralCat.{w, u} k ι E}
  (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).toGrayCat.hom i j),
    (((F.map u).functor.fn i j).map x y).Faithful)
  (hG : ∀ {p q : Q} (u : p ⟶ q) (i j : ι) (x y : (G.obj p).toGrayCat.hom i j),
    (((G.map u).functor.fn i j).map x y).Faithful)
  (hH : ∀ {p q : R} (u : p ⟶ q) (i j : ι) (x y : (H.obj p).toGrayCat.hom i j),
    (((H.map u).functor.fn i j).map x y).Faithful)

/-- The strict functor of a natural transformation from a restriction. -/
def centralMor (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : centralSections F hF ⟶ centralSections G hG :=
  sectionsMap (F := F ⋙ underlying k ι E) (G := G ⋙ underlying k ι E)
    (fun u i j x y => hF u i j x y) (fun u i j x y => hG u i j x y) r
    (Functor.whiskerRight η (underlying k ι E))

theorem centralMor_value (r : Q ⥤ P) (η : r ⋙ F ⟶ G) (q : Q) :
    centralMor hF hG r η ≫ centralValue G hG q =
      (valueOver F hF (r.obj q) ≫ η.app q).functor :=
  sectionsMap_value _ _ _ _ _

theorem squareWord_mor (r : Q ⥤ P) (η : r ⋙ F ⟶ G) {i : ι}
    (z : (centralSections F hF).EndUnit i) {q q' : Q} (u : q ⟶ q') :
    squareWord hG (((centralMor hF hG r η).endMap i).obj z) u =
      mapFun ((η.app q').functor.fn i i) (squareWord hF z (r.map u)) := by
  refine (cell_naturality_arr (arr_castEnd _ _) u).trans ?_
  exact ((GrayDiagram.ofNatTrans (fun u i j x y => hF u i j x y) (fun u i j x y => hG u i j x y) r
    (Functor.whiskerRight η (underlying k ι E))).hom i i).cell_pushSquare z u

theorem centralMor_square (r : Q ⥤ P) (η : r ⋙ F ⟶ G) {q q' : Q} (u : q ⟶ q') (i : ι) (e : E) :
    mapFun ((G.map u).functor.fn i i)
          (cell (compatIso (valueOver F hF (r.obj q) ≫ η.app q) i e).hom) *
        cell (compatIso (G.map u) i e).hom =
      squareWord hG (((centralMor hF hG r η).endMap i).obj ((sectionsFn F hF i).obj e)) u *
        cell (compatIso (valueOver F hF (r.obj q') ≫ η.app q') i e).hom := by
  have h (p : Q) : cell (compatIso (valueOver F hF (r.obj p) ≫ η.app p) i e).hom =
      cell (compatIso (η.app p) i e).hom := by
    rw [cell_compatIso_comp, cell_valueOver, map_one, one_mul]
  rw [h, h, squareWord_mor]
  have e₁ := cell_compatIso_comp (η.app q) (G.map u) i e
  have e₂ := cell_compatIso_comp (F.map (r.map u)) (η.app q') i e
  refine e₁.symm.trans ((cell_compatIso_congr (η.naturality u).symm i e).trans (e₂.trans ?_))
  exact congrArg (fun a => mapFun _ a * _) (cell_centralSquare F hF i e (r.map u)).symm

/-- The morphism over `E` of a natural transformation from a restriction. -/
def overMap (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : sectionsOver F hF ⟶ sectionsOver G hG :=
  liftOver hG (X := sectionsOver F hF) (centralMor hF hG r η)
    (fun q => valueOver F hF (r.obj q) ≫ η.app q) (centralMor_value hF hG r η)
    fun u i e => centralMor_square hF hG r η u i e

theorem overMap_value (r : Q ⥤ P) (η : r ⋙ F ⟶ G) (q : Q) :
    overMap hF hG r η ≫ valueOver G hG q = valueOver F hF (r.obj q) ≫ η.app q :=
  liftOver_valueOver hG _ _ (centralMor_value hF hG r η)
    (fun u i e => centralMor_square hF hG r η u i e) q

/-- The cone of linear Gray categories of a cone over `E`. -/
def centralCone {X : CentralCat.{w, u} k ι E} (c : (Functor.const P).obj X ⟶ F) :
    (Functor.const P).obj X.toGrayCat ⟶ F ⋙ underlying k ι E where
  app p := (c.app p).functor
  naturality _ _ u := congrArg CentralCat.Hom.functor (c.naturality u)

/-- The strict functor to constant coherent sections of a cone. -/
def centralConst {X : CentralCat.{w, u} k ι E} (c : (Functor.const P).obj X ⟶ F) :
    X.toGrayCat ⟶ centralSections F hF :=
  sectionsConst (F := F ⋙ underlying k ι E) (fun u i j x y => hF u i j x y) (centralCone c)

theorem centralConst_value {X : CentralCat.{w, u} k ι E} (c : (Functor.const P).obj X ⟶ F)
    (p : P) : centralConst hF c ≫ centralValue F hF p = (c.app p).functor :=
  sectionsConst_value _ _ _

theorem squareWord_const {X : CentralCat.{w, u} k ι E} (c : (Functor.const P).obj X ⟶ F) {i : ι}
    (z : X.toGrayCat.EndUnit i) {p q : P} (u : p ⟶ q) :
    squareWord hF (((centralConst hF c).endMap i).obj z) u = 1 := by
  refine (cell_naturality_arr (arr_castEnd _ _) u).trans ?_
  exact ((GrayDiagram.ofCone (F := F ⋙ underlying k ι E) (fun u i j x y => hF u i j x y)
    (centralCone c)).hom i i).cell_constHom z u

theorem centralConst_square {X : CentralCat.{w, u} k ι E} (c : (Functor.const P).obj X ⟶ F)
    {p q : P} (u : p ⟶ q) (i : ι) (e : E) :
    mapFun ((F.map u).functor.fn i i) (cell (compatIso (c.app p) i e).hom) *
        cell (compatIso (F.map u) i e).hom =
      squareWord hF (((centralConst hF c).endMap i).obj ((X.central.fn i).obj e)) u *
        cell (compatIso (c.app q) i e).hom := by
  rw [squareWord_const, one_mul, ← cell_compatIso_comp]
  exact cell_compatIso_congr ((c.naturality u).symm.trans (Category.id_comp (c.app q))) i e

/-- The morphism over `E` to constant coherent sections of a cone. -/
def overConst {X : CentralCat.{w, u} k ι E} (c : (Functor.const P).obj X ⟶ F) :
    X ⟶ sectionsOver F hF :=
  liftOver hF (centralConst hF c) c.app (centralConst_value hF c)
    fun u i e => centralConst_square hF c u i e

theorem overConst_value {X : CentralCat.{w, u} k ι E} (c : (Functor.const P).obj X ⟶ F) (p : P) :
    overConst hF c ≫ valueOver F hF p = c.app p :=
  liftOver_valueOver hF _ _ (centralConst_value hF c)
    (fun u i e => centralConst_square hF c u i e) p

theorem overMap_id : overMap hF hF (𝟭 P) F.leftUnitor.hom = 𝟙 (sectionsOver F hF) :=
  over_ext hF (sectionsMap_id (F := F ⋙ underlying k ι E) fun u i j x y => hF u i j x y)
    fun p => (overMap_value hF hF _ _ p).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem overMap_comp (r : Q ⥤ P) (η : r ⋙ F ⟶ G) (s : R ⥤ Q) (ζ : s ⋙ G ⟶ H) :
    overMap hF hG r η ≫ overMap hG hH s ζ = overMap hF hH (s ⋙ r)
      ((Functor.associator s r F).hom ≫ Functor.whiskerLeft s η ≫ ζ) :=
  over_ext hH (sectionsMap_comp (F := F ⋙ underlying k ι E) (G := G ⋙ underlying k ι E)
    (H := H ⋙ underlying k ι E) (fun u i j x y => hF u i j x y) (fun u i j x y => hG u i j x y)
    (fun u i j x y => hH u i j x y) r (Functor.whiskerRight η (underlying k ι E)) s
    (Functor.whiskerRight ζ (underlying k ι E))) fun q => by
    rw [Category.assoc, overMap_value, ← Category.assoc, overMap_value, overMap_value,
      Category.assoc]
    exact congrArg (_ ≫ ·) (Category.id_comp _).symm

theorem comp_overConst {X Y : CentralCat.{w, u} k ι E} (Φ : Y ⟶ X)
    (c : (Functor.const P).obj X ⟶ F) :
    Φ ≫ overConst hF c = overConst hF ((Functor.const P).map Φ ≫ c) :=
  over_ext hF (comp_sectionsConst (F := F ⋙ underlying k ι E) (fun u i j x y => hF u i j x y)
    Φ.functor (centralCone c)) fun p => by
    rw [Category.assoc, overConst_value, overConst_value]
    rfl

theorem overConst_map {X : CentralCat.{w, u} k ι E} (c : (Functor.const P).obj X ⟶ F)
    (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : overConst hF c ≫ overMap hF hG r η =
      overConst hG (Functor.whiskerLeft r c ≫ η) :=
  over_ext hG (sectionsConst_map (F := F ⋙ underlying k ι E) (G := G ⋙ underlying k ι E)
    (fun u i j x y => hF u i j x y) (fun u i j x y => hG u i j x y) (centralCone c) r
    (Functor.whiskerRight η (underlying k ι E))) fun q => by
    rw [Category.assoc, overMap_value, ← Category.assoc, overConst_value, overConst_value]
    rfl

end FurtherProofs.CoherentSections
