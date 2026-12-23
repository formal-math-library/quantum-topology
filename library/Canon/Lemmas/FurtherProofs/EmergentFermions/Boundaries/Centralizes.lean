/-
Half-braided objects that centralize a central homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Factors
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Squares

/-!
# Objects that centralize a central homomorphism

Let `K : Z ⟶ C` be a central homomorphism. A half-braided object `X` of `C` centralizes `K` when its
half-braiding at `K y` is inverse to that of `K y` at `X`, naturally and compatibly with tensor
products, for all objects `y` of `Z`.

* `FurtherProofs.EmergentFermions.CentralizesBy`: the trivialisations.
* `FurtherProofs.EmergentFermions.Centralizes`: such trivialisations exist.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}

/-- Trivialisations of the double half-braidings of `X` with the images of `K` that are natural and
compatible with tensor products. -/
structure CentralizesBy (K : CentralHomomorphism Br C) (X : HalfBraided C)
    (t : ∀ y : Z, X.braiding.app (K.obj y) ≫ (K.halfBraiding y).app X.obj ≅ 𝟙 _) : Prop where
  natural {y y' : Z} (g : y ⟶ y') :
    (pasteNat (X.braiding.squares (K.map g)) (K.cell g X.obj)).hom ≫
        (t y).hom ▷ C.tensorHom (𝟙 X.obj) (K.map g) ≫ (λ_ _).hom =
      C.tensorHom (𝟙 X.obj) (K.map g) ◁ (t y').hom ≫ (ρ_ _).hom
  tensor (y z : Z) : ∃ T : X.braiding.app (C.tensorObj (K.obj y) (K.obj z)) ≫
      tensorFamily (K.halfBraiding y).app (K.halfBraiding z).app X.obj ≅ 𝟙 _,
    LegsComm (Bicategory.sqVPaste (X.braiding.squares ((Descent.hom K).χApp y z)).symm
        (K.tensorLift y z X.obj).symm) (Bicategory.unitSquare _) T.hom
        (t (MZ.tensorObj y z)).hom ∧
      Descent.tensorCell C.toTensorAssociator X.obj (K.obj y) (K.obj z) T =
        Descent.factorsCell (X.braiding.monoidality (K.obj y) (K.obj z))
          (hexagonCell (K.halfBraiding y).app (K.halfBraiding z).app X.obj) (t y) (t z)

/-- A half-braided object **centralizes** a central homomorphism when its double half-braidings with
the images are trivialised, naturally and compatibly with tensor products. -/
def Centralizes (K : CentralHomomorphism Br C) (X : HalfBraided C) : Prop :=
  ∃ t, CentralizesBy K X t

end FurtherProofs.EmergentFermions
