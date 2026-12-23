import Canon.BordismPresentation.StringNet.Lines
import Canon.TensorCat.TubeCategory

/-!
# Cut nets between lines of positive strands

The line of strands that all run outwards has the tensor product of their colours as its object.

## Main definitions and results

* `FurtherTheorems.AnnularNets.lineObj_map_true`: the object of such a line.
* `FurtherTheorems.AnnularNets.homCast`: cut nets between equal objects.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Autonomous TensorCat
open BordismPresentation.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The object of a line of strands that all run outwards. -/
theorem lineObj_map_true [RightRigidCategory C] (L : List C) :
    lineObj (L.map fun X => (X, true)) = listObj (fun X => X) L := by
  induction L with
  | nil => rfl
  | cons X L ih => exact congrArg (X ⊗ ·) ih

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] {U U' V V' W W' : C}

/-- Cut nets between equal objects. -/
def homCast (eV : V = V') (eW : W = W') : Tube.Hom k V W ≃ₗ[k] Tube.Hom k V' W' :=
  eV ▸ eW ▸ LinearEquiv.refl k _

/-- The class of a cut net between equal objects. -/
theorem homCast_mk (eV : V = V') (eW : W = W') {X : C} (f : X ⊗ V ⟶ W ⊗ X) :
    homCast k eV eW (Tube.mk k X f) =
      Tube.mk k X (X ◁ eqToHom eV.symm ≫ f ≫ eqToHom eW ▷ X) := by
  subst eV eW
  simp [homCast]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Stacked cut nets between equal objects. -/
theorem homCast_comp (eU : U = U') (eV : V = V') (eW : W = W') (f : Tube.Hom k U V)
    (g : Tube.Hom k V W) : homCast k eU eW (Tube.comp k U V W f g) =
      Tube.comp k U' V' W' (homCast k eU eV f) (homCast k eV eW g) := by
  subst eU eV eW
  rfl

end FurtherTheorems.AnnularNets
