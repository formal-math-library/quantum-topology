import Canon.Lemmas.Bicategory.TransformationCubes
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverFamily

/-!
# Images of half-braided objects

Let `H` be a monoidal homomorphism. We say when a half-braided object of the target is the image of
one of the source: their half-braidings agree over an equivalence, at all objects that are
equivalent to values of `H`. The definition needs the cells of half-braidings only, not their laws.

## Main definitions

* `FurtherProofs.EmergentFermions.BraidingCells`: the cells of a half-braiding.
* `FurtherProofs.EmergentFermions.BraidingCells.IsImage`
* `FurtherProofs.EmergentFermions.IsBraidedImage`
* `FurtherProofs.EmergentFermions.AreTensorEquivalent`: monoidal homomorphisms that are equivalent
  with their tensor products.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D]

/-- The cells of a half-braiding, without their laws. -/
structure BraidingCells (S : TensorAssociator B) (a : B) where
  /-- The 1-morphisms that pass the objects. -/
  app : BraidFamily S a
  /-- Their naturality squares. -/
  squares : FamilySquares S app
  /-- Their monoidality cells. -/
  monoidality (x y : B) : MonoidalityCell S app x y

/-- The cells of a half-braiding. -/
def _root_.HigherFusion.TwoHalfBraiding.cells {MB : MonoidalBicategory B} {a : B}
    (h : TwoHalfBraiding MB a) : BraidingCells MB.toTensorAssociator a :=
  ⟨h.app, h.squares, h.monoidality⟩

section Cells

variable {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}

/-- Braiding cells of the target of a monoidal homomorphism are the images of some of the source. -/
def BraidingCells.IsImage (H : MonoidalHomomorphismData U U') {a : B} {z : D}
    (X : BraidingCells S a) (Z : BraidingCells S' z) : Prop :=
  ∃ (e : z ⟶ H.obj a) (sq : BraidSquares H e X.app Z.app), Bicategory.IsEquivalence e ∧
    SquaresNatural sq X.squares Z.squares ∧ SquaresMonoidal sq X.monoidality Z.monoidality

/-- Two monoidal homomorphisms are equivalent by a transformation that respects their tensor
products. -/
def AreTensorEquivalent (H H' : MonoidalHomomorphismData U U') : Prop :=
  ∃ θ : MonoidalTransformationData H H', (∀ a, Bicategory.IsEquivalence (θ.app a)) ∧ θ.MBTA1

end Cells

/-- A half-braided object of the target of a monoidal homomorphism is the image of one of the
source. -/
def IsBraidedImage {MB : MonoidalBicategory B} {MD : MonoidalBicategory D}
    (H : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit) (X : HalfBraided MB)
    (Y : HalfBraided MD) : Prop :=
  X.braiding.cells.IsImage H Y.braiding.cells

end FurtherProofs.EmergentFermions
