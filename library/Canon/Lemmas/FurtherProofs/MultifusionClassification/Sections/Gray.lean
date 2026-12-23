import Canon.Lemmas.Bicategory.EquivalenceCancellation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Basic
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Cast

/-!
# Diagrams of linear Gray categories

## Main definitions

* `GrayDiagram k P ι`: diagrams of linear Gray categories and strict functors that are faithful on
  2-morphisms;
* `GrayDiagram.hom`: the diagrams of their 2-categories of morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells
open GrayCategories (GrayBox toBox boxHom arr cell_eq_iff)

variable (k : Type w) [Field k] (P : Type u) [SmallCategory P] (ι : Type)

/-- A diagram of linear Gray categories and strict functors that are faithful on 2-morphisms. -/
structure GrayDiagram where
  /-- The linear Gray categories. -/
  box (p : P) : GrayBox.{w, u} k ι
  /-- The strict functors. -/
  map {p q : P} (u : p ⟶ q) : GrayBox.Hom (box p) (box q) fun i => i
  /-- They are faithful on 2-morphisms. -/
  faithful {p q : P} (u : p ⟶ q) (i j : ι) (x y : (box p).hom i j) :
    (((map u).fn i j).map x y).Faithful
  /-- Identities act trivially on objects. -/
  obj_id (p : P) (i j : ι) (a : (box p).hom i j) : (map (𝟙 p)).obj i j a = a
  /-- Composites act one after the other on objects. -/
  obj_comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (i j : ι) (a : (box p).hom i j) :
    (map (u ≫ v)).obj i j a = (map v).obj i j ((map u).obj i j a)
  /-- Identities act trivially. -/
  fn_id (p : P) (i j : ι) (a b : (box p).hom i j) :
    HEq (((map (𝟙 p)).fn i j).map a b) (𝟭 (a ⟶ b))
  /-- Composites act one after the other. -/
  fn_comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (i j : ι) (a b : (box p).hom i j) :
    HEq (((map (u ≫ v)).fn i j).map a b)
      (((map u).fn i j).map a b ⋙ ((map v).fn i j).map _ _)

variable {k P ι}

/-- The diagram of 2-categories of morphisms of a diagram of linear Gray categories. -/
@[reducible]
def GrayDiagram.hom (D : GrayDiagram.{w, u} k P ι) (i j : ι) : TwoDiagram.{w, u} k P where
  cat p := (D.box p).hom i j
  onObj u := (D.map u).obj i j
  fn u := (D.map u).fn i j
  faithful u := D.faithful u i j
  onObj_id p := D.obj_id p i j
  onObj_comp u v := D.obj_comp u v i j
  fn_id p := D.fn_id p i j
  fn_comp u v := D.fn_comp u v i j

/-- A product of equivalences is an equivalence. -/
theorem isEquivalence_box (G : GrayBox.{w, u} k ι) {i j l : ι} {x x' : G.hom i j} {y y' : G.hom j l}
    {f : x ⟶ x'} {g : y ⟶ y'} (hf : Bicategory.IsEquivalence f) (hg : Bicategory.IsEquivalence g) :
    Bicategory.IsEquivalence (G.box f g) := by
  obtain ⟨f', ⟨e₁⟩, ⟨e₂⟩⟩ := hf
  obtain ⟨g', ⟨e₃⟩, ⟨e₄⟩⟩ := hg
  exact ⟨G.box f' g',
    ⟨eqToIso (G.box_id x y).symm ≪≫ G.mapIso e₁ e₃ ≪≫ (G.comp f g f' g').symm⟩,
    ⟨G.comp f' g' f g ≪≫ G.mapIso e₂ e₄ ≪≫ eqToIso (G.box_id x' y')⟩⟩

theorem isEquivalence_eqToHom {B : Type*} [Bicategory B] {a b : B} (h : a = b) :
    Bicategory.IsEquivalence (eqToHom h) := by
  subst h
  exact isEquivalence_id a

namespace GrayDiagram

variable (D : GrayDiagram.{w, u} k P ι) {i j l m : ι} {p q r : P} (u : p ⟶ q) (v : q ⟶ r)
  {x x' x'' : (D.box p).hom i j} {y y' y'' : (D.box p).hom j l}

theorem cell_act₂_map {f f' : x ⟶ x'} {g g' : y ⟶ y'} (α : f ⟶ f') (β : g ⟶ g') :
    GrayCategories.cell ((D.hom i l).act₂ u ((D.box p).map α β)) =
      GrayCategories.cell ((D.box q).map ((D.hom i j).act₂ u α) ((D.hom j l).act₂ u β)) :=
  (D.map u).map α β

theorem arr_act_box (f : x ⟶ x') (g : y ⟶ y') : arr ((D.hom i l).act u ((D.box p).box f g)) =
    arr ((D.box q).box ((D.hom i j).act u f) ((D.hom j l).act u g)) := by
  have h := cell_act₂_map D u (𝟙 f) (𝟙 g)
  rwa [TwoDiagram.act₂_id, TwoDiagram.act₂_id, (D.box q).map_id, (D.box p).map_id,
    TwoDiagram.act₂_id] at h

theorem cell_act₂_comp (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    cell ((D.hom i l).act₂ u ((D.box p).comp f g f' g').hom) =
      boxComp (D.box q) ((D.hom i j).act u f) ((D.hom j l).act u g)
        ((D.hom i j).act u f') ((D.hom j l).act u g') :=
  cell_of_cell ((D.map u).comp f g f' g')

end GrayDiagram

end FurtherProofs.CoherentSections
