import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.TensorCat.TC.Presentation

/-!
# Strict morphisms as arrows

A strict morphism from `x` to `y` in a multi-simplicial space gives a point of the space of arrows
from `x` to `y`.  Both have the same underlying edge.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat.NUpleSimplicialSpace (objMap)
open TensorCat.TCPresentation (homSpaceArrow)

namespace HigherCat.Bridge

/-- A strict morphism and its image in the space of arrows have the same underlying edge. -/
theorem objMap_homSpaceArrow_homTo {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj)
    (z : (Canon.MultiSimplicialSpace.Hom x y).Object) :
    objMap (homSpaceArrow X x y) (objMap (homTo X x y) z) =
      objMap ((sliceIso X).hom.app (op ⦋1⦌)) z.1 :=
  congrArg (fun φ => φ.app (op ⦋0⦌) z)
    (hoPullback.lift_fst (homι_sliceIso_ends_app x y (op (zeroIndex n))))

end HigherCat.Bridge
