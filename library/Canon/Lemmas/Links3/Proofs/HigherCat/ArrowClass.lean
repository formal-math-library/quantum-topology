import Canon.Lemmas.Links3.Proofs.HigherCat.ComponentCategory
import Canon.Published3.SegalSpace.Composition

/-!
# Classes of morphisms in the homotopy category of a Segal space

Let `Y` be an injectively fibrant multi-simplicial space that is a Segal space in the first
direction.  The class `Canon.MultiSimplicialSpace.morphismClass f` of a morphism `f` of `Y` is its
official class `Published3.SegalSpace.arrowClass`, taken in the line of `Y` along the first index.

## Main definitions and results

* `Published3.Links.ArrowClass.lineArrow`: a morphism as an arrow of the line.
* `Published3.Links.ArrowClass.homClassEquiv_morphismClass`: the two classes.
-/

namespace Published3.Links.ArrowClass

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon Canon.MultiSimplicialSpace

variable {n : ℕ} {Y : MultiSimplicialSpace.{0} (n + 1)} {x y : Y.Object}

/-- A morphism from `x` to `y` as an arrow of the line of `Y` along the first index: the same edge,
between the images of `x` and `y`. -/
def lineArrow (f : (Hom x y).Object) :
    (SegalSpace.mappingSpace (ofSimplicial.obj (firstLine Y)) (lineObject x) (lineObject y)).Obj :=
  ⟨f.1, (SegalSpace.mem_level_zero_iff (X := ofSimplicial.obj (firstLine Y)) (a := 1)
    ![lineObject x, lineObject y] (op (zeroIndex 0)) f.1).2 fun i =>
      (vertexMap_hom f i).symm.trans
        (ofSimplicial_objZero (firstLine Y) (![lineObject x, lineObject y] i)).symm⟩

/-- **The class of a morphism** in the proofs is the official class of the arrow, under the
bijection between the two homotopy categories of the line. -/
theorem homClassEquiv_morphismClass (hY : IsInjectivelyFibrant Y)
    (hS : ∀ l, (Y.direction 0 l).IsSegalSpace) (f : (Hom x y).Object) :
    SegalHomotopy.homClassEquiv (isSegalSpace_firstLine hY hS) (lineObject x) (lineObject y)
      (morphismClass f) = SegalSpace.arrowClass (lineArrow f) :=
  SegalHomotopy.homClassEquiv_ofSimplex (X := firstLine Y) (isSegalSpace_firstLine hY hS)
    (x := lineObject x) (y := lineObject y) f.1 (vertexMap_hom f 0).symm (vertexMap_hom f 1).symm
    (vertexMap_hom f)

end Published3.Links.ArrowClass
