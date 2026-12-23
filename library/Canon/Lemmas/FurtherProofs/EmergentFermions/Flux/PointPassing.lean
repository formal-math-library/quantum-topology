import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit

/-!
# Endomorphisms of the unit passing an object

* `FurtherProofs.EmergentFermions.PointPassing`: automorphisms of `p ≫ g`, for endomorphisms `p`
  of the unit and points `g` of an object `a`, with the laws of a braided module category.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- The way in which endomorphisms `p` of the unit pass an object `a`, at the points `g` of `a`: the
points are a module category over the endomorphisms of the unit, braided by `endSwap θ`, and the
automorphisms of `p ≫ g` make it a braided module category. -/
structure PointPassing (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅
    MC.tensorUnit.rApp MC.tensorUnit.unit) (a : M) where
  /-- The automorphisms at the points. -/
  pass (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
    p ≫ g ≅ p ≫ g
  naturality_left {p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (η : p ⟶ q)
    (g : MC.tensorUnit.unit ⟶ a) : η ▷ g ≫ (pass q g).hom = (pass p g).hom ≫ η ▷ g
  naturality_right (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)
    {g g' : MC.tensorUnit.unit ⟶ a} (ζ : g ⟶ g') :
    p ◁ ζ ≫ (pass p g').hom = (pass p g).hom ≫ p ◁ ζ
  /-- The value at the composite of an endomorphism of the unit with a point. -/
  comp_point (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
    (pass p (q ≫ g)).hom = (α_ p q g).inv ≫ (MC.tensorUnit.endSwap θ q p).inv ▷ g ≫
      (α_ q p g).hom ≫ q ◁ (pass p g).hom ≫ (α_ q p g).inv ≫
        (MC.tensorUnit.endSwap θ p q).inv ▷ g ≫ (α_ p q g).hom
  /-- The value of a composite of endomorphisms of the unit. -/
  comp (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
    (pass (p ≫ q) g).hom = (α_ p q g).hom ≫ p ◁ (pass q g).hom ≫ (α_ p q g).inv ≫
      (MC.tensorUnit.endSwap θ q p).inv ▷ g ≫ (α_ q p g).hom ≫ q ◁ (pass p g).hom ≫
        (α_ q p g).inv ≫ (MC.tensorUnit.endSwap θ q p).hom ▷ g

end FurtherProofs.EmergentFermions
