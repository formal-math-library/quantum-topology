/-
The first shuffle polytope of half-braided objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Hexagonators

/-!
# The braiding of one half-braided object with three

* `FurtherProofs.EmergentFermions.CentreLaws.shuffleOneThree`: the law of the braiding of one
  object with a product of three is the coherence of its half-braiding.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

namespace FurtherProofs.EmergentFermions.CentreLaws

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} (L : CentreLaws MC)

/-- The shuffle polytope of one object past three is the cocycle law of its half-braiding. -/
theorem shuffleOneThree : L.hexagonators.ShuffleOneThree L.pentagonator := fun X Y Z W => by
  let n : FamilySquares MC.toTensorAssociator X.braiding.app := fun g =>
    crossSquare X.braiding.squares (idCell X.braiding.app) g
  let m : FamilySquares MC.toTensorAssociator X.braiding.app := fun g => X.braiding.squares g
  have e : @n = @m := by
    funext x x' g
    exact crossSquare_idCell g
  exact Subtype.ext ((congrArg (fun n : FamilySquares MC.toTensorAssociator X.braiding.app =>
    cocycleA MC.pentagonator n X.braiding.monoidality Y.obj Z.obj W.obj) e).trans
      (X.braiding.cocycle Y.obj Z.obj W.obj))

end FurtherProofs.EmergentFermions.CentreLaws
