/-
Trivialised double half-braidings.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Factors
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Squares

/-!
# Trivialised double half-braidings

The half-braidings of two half-braided objects `X` and `Y` at one another compose to a 1-morphism of
the centre. We say when a trivialisation of it is a 2-morphism of the centre, and when
trivialisations at `Y` and `Y'` multiply to one at an object to which `Y ⊗ Y'` has a 1-morphism.

* `FurtherProofs.EmergentFermions.IsCentralTrivialisation`
* `FurtherProofs.EmergentFermions.Multiply`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {X Y Y' W : HalfBraided C}

/-- A trivialisation of the double half-braiding of two half-braided objects is **central** when it
is compatible with the cells of the two braidings. -/
def IsCentralTrivialisation (t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _) : Prop :=
  CellCompatible
    (compCell (braidingCell X.braiding.squares X.braiding.monoidality Y.braiding.app)
      (braidingCell Y.braiding.squares Y.braiding.monoidality X.braiding.app))
    (idCell (tensorFamily X.braiding.app Y.braiding.app)) t.hom

/-- Trivialisations of the double half-braidings of `X` with `Y` and with `Y'` **multiply** to one
with `W` along a 1-morphism `e : Y ⊗ Y' ⟶ W` with a cell at `X`: the trivialisation at `Y ⊗ Y'` that
is pasted from them commutes with `e`. -/
def Multiply {e : C.tensorObj Y.obj Y'.obj ⟶ W.obj}
    (c : C.tensorHom e (𝟙 X.obj) ≫ W.braiding.app X.obj ≅
      tensorFamily Y.braiding.app Y'.braiding.app X.obj ≫ C.tensorHom (𝟙 X.obj) e)
    (t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _)
    (t' : X.braiding.app Y'.obj ≫ Y'.braiding.app X.obj ≅ 𝟙 _)
    (r : X.braiding.app W.obj ≫ W.braiding.app X.obj ≅ 𝟙 _) : Prop :=
  ∃ T : X.braiding.app (C.tensorObj Y.obj Y'.obj) ≫
      tensorFamily Y.braiding.app Y'.braiding.app X.obj ≅ 𝟙 _,
    SquareComm (pasteNat (X.braiding.squares e) c) (idNat _) T.hom r.hom ∧
      Descent.tensorCell C.toTensorAssociator X.obj Y.obj Y'.obj T =
        Descent.factorsCell (X.braiding.monoidality Y.obj Y'.obj)
          (hexagonCell Y.braiding.app Y'.braiding.app X.obj) t t'

end FurtherProofs.EmergentFermions
