import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.GrayCat

/-!
# The values of coherent sections

## Main definitions

* `GrayDiagram.evaluation`: the strict functor to the values of coherent sections at an object.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (GrayBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type} {P : Type u} [SmallCategory P]
  [Finite (ConnectedComponents P)]

/-- The 2-functor to the values at an object. -/
def TwoDiagram.evaluation (D : TwoDiagram.{w, u} k P) (p : P) :
    LinearTwoFun D.sections (D.cat p) fun x => x.obj p where
  map _ _ :=
    { obj := fun f => f.app p
      map := fun η => η.app p
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  linear _ _ := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The strict functor to the values at an object. -/
def GrayDiagram.evaluation (D : GrayDiagram.{w, u} k P ι) (p : P) :
    GrayBox.Hom D.sections (D.box p) fun i => i where
  obj _ _ x := x.obj p
  fn i j := (D.hom i j).evaluation p
  obj_unit _ := rfl
  map _ _ := rfl
  comp _ _ _ _ := rfl

end FurtherProofs.CoherentSections
