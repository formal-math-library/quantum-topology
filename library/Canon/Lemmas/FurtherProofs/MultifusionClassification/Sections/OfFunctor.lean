import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FunctorExt

/-!
# Coherent sections of functors to linear Gray categories

## Main definitions

* `functorToBox`: strict functors to the products of a linear Gray category;
* `GrayDiagram.ofFunctor`: the diagram of a functor to linear Gray categories;
* `GrayDiagram.ofNatTrans`, `GrayDiagram.ofCone`: the transformations and cones of diagrams.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open GrayCategories (GrayBox toBox heq_functor functorOfBox)

variable {k : Type w} [Field k] {ι : Type}

/-- A strict functor to the products of a linear Gray category. -/
def functorToBox {E : GrayBox.{w, u} k ι} {D : LinearGrayCat.{w, u} k ι}
    (Φ : GrayBox.Hom E (toBox D) fun i => i) : E.toGrayCat ⟶ D where
  obj := Φ.obj
  fn := Φ.fn
  obj_unit := Φ.obj_unit
  obj_tensor := Φ.obj_tensor
  fn_left a x y := heq_functor (Φ.obj_tensor a x) (Φ.obj_tensor a y) fun α =>
    (Φ.map (𝟙 (𝟙 a)) α).trans (((toBox D).map_congr (Φ.cell_id_id a) rfl).trans
      (GrayCategories.cell_id_boxMap _ _))
  fn_right b x y := heq_functor (Φ.obj_tensor x b) (Φ.obj_tensor y b) fun α =>
    (Φ.map α (𝟙 (𝟙 b))).trans (((toBox D).map_congr rfl (Φ.cell_id_id b)).trans
      (GrayCategories.cell_boxMap_id _ _))
  fn_interchange p q := (GrayCategories.cell_eq_iff.1 ((Φ.cell_fn_interchange p q).trans
    (((toBox D).cell_interchange _ _).trans
      (GrayCategories.cell_boxComp_interchange _ _).symm))).2.2.2.2

variable {P : Type u} [SmallCategory P]

/-- The diagram of a functor to linear Gray categories. -/
def GrayDiagram.ofFunctor (F : P ⥤ LinearGrayCat.{w, u} k ι)
    (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).hom i j),
      (((F.map u).fn i j).map x y).Faithful) : GrayDiagram.{w, u} k P ι where
  box p := toBox (F.obj p)
  map u := GrayCategories.boxHom (F.map u)
  faithful u := hF u
  obj_id p i j a := by
    change (F.map (𝟙 p)).obj i j a = a
    rw [F.map_id]; rfl
  obj_comp u v i j a := by
    change (F.map (u ≫ v)).obj i j a = _
    rw [F.map_comp]; rfl
  fn_id p i j a b := by
    change HEq (((F.map (𝟙 p)).fn i j).map a b) _
    rw [F.map_id]; rfl
  fn_comp u v i j a b := by
    change HEq (((F.map (u ≫ v)).fn i j).map a b) _
    rw [F.map_comp]; rfl

theorem cell_functor_congr {D E : LinearGrayCat.{w, u} k ι} {Φ Ψ : D ⟶ E} (h : Φ = Ψ) {i j : ι}
    {x y : D.hom i j} {f g : x ⟶ y} (η : f ⟶ g) :
    GrayCategories.cell (((LinearGrayCat.Functor.fn Φ i j).map x y).map η) =
      GrayCategories.cell (((LinearGrayCat.Functor.fn Ψ i j).map x y).map η) := by
  subst h; rfl

namespace GrayDiagram

variable {Q R : Type u} [SmallCategory Q] [SmallCategory R] {F : P ⥤ LinearGrayCat.{w, u} k ι}
  {G : Q ⥤ LinearGrayCat.{w, u} k ι} {H : R ⥤ LinearGrayCat.{w, u} k ι}
  {hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).hom i j),
    (((F.map u).fn i j).map x y).Faithful}
  {hG : ∀ {p q : Q} (u : p ⟶ q) (i j : ι) (x y : (G.obj p).hom i j),
    (((G.map u).fn i j).map x y).Faithful}
  {hH : ∀ {p q : R} (u : p ⟶ q) (i j : ι) (x y : (H.obj p).hom i j),
    (((H.map u).fn i j).map x y).Faithful}

variable (hF hG) in
/-- The transformation of diagrams of a natural transformation. -/
def ofNatTrans (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : Mor r (ofFunctor F hF) (ofFunctor G hG) where
  fn q := GrayCategories.boxHom (η.app q)
  natural u _ _ _ _ _ _ θ := cell_functor_congr (η.naturality u) θ

variable (hF) in
/-- The cone of diagrams of a cone. -/
def ofCone {X : LinearGrayCat.{w, u} k ι} (c : (Functor.const P).obj X ⟶ F) :
    Cone (toBox X) (ofFunctor F hF) where
  fn p := GrayCategories.boxHom (c.app p)
  natural {_ q} u _ _ _ _ _ _ θ :=
    (cell_functor_congr ((c.naturality u).symm.trans (Category.id_comp (c.app q))) θ)

end GrayDiagram

end FurtherProofs.CoherentSections
