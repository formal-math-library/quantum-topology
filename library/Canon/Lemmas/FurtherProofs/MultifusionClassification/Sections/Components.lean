import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Basic

/-!
# Components of 2-morphisms of coherent sections
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram.Section

variable {x y z t : D.Section} (p : P)

theorem cell_app_comp {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    cell ((η ≫ θ).app p) = cell (η.app p) * cell (θ.app p) := cell_comp _ _

theorem cell_app_whiskerLeft (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    cell ((f ◁ η).app p) = left (f.app p) (cell (η.app p)) := (left_cell _ _).symm

theorem cell_app_whiskerRight {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    cell ((η ▷ h).app p) = right (h.app p) (cell (η.app p)) := (right_cell _ _).symm

theorem cell_app_associator_hom (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    cell ((α_ f g h).hom.app p) = 1 := cell_associator_hom _ _ _

theorem cell_app_leftUnitor_inv (f : x ⟶ y) : cell ((λ_ f).inv.app p) = 1 :=
  cell_leftUnitor_inv _

theorem cell_app_rightUnitor_hom (f : x ⟶ y) : cell ((ρ_ f).hom.app p) = 1 :=
  cell_rightUnitor_hom _

end TwoDiagram.Section

end FurtherProofs.CoherentSections
