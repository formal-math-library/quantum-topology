import Canon.Bridge.Proofs.Bord2.Geometry.Biequivalence
import Canon.Published2.TwoBordism.VerticalComposite

/-!
# Vertical composition of 2-morphisms of the bordism bicategory

The proofs have a model of the two-dimensional bordism bicategory in which bordisms are submanifolds
of a Hilbert space with a time coordinate, and 2-morphisms are classes of surfaces with a second
coordinate, the height.  Such a surface, cut to a square of times and heights, is an official
bordism with corners, and this is a bijection from the 2-morphisms of the model to the official
ones.

## Main results

* `Published2.Links.ExtendedBordism.twoCellEquiv`: the bijection of 2-morphisms.
* `Published2.Links.ExtendedBordism.twoCellEquiv_vcomp`: it respects vertical composition.
-/

open Bridge.Bord2

noncomputable section

namespace Published2.Links.ExtendedBordism

variable {X Y : Canon.BordismPoints ℤˣ} {M N P : Canon.MooreBordism X Y}

/-- The 2-morphisms of the model of the proofs between two bordisms of signed points are the
official classes of bordisms with corners: a surface goes to its part over a square of times and
heights. -/
def twoCellEquiv (M N : Canon.MooreBordism X Y) :
    Canon.TwoCell M N ≃ BordismB.TwoBordism.Class (orientedSlab M) (orientedSlab N) :=
  Equiv.ofBijective _ (bijective_orientedSquareClass M N)

/-- **Vertical composition agrees.**  In the model a surface is put above another one; the class of
the result is the official vertical composite of the classes, the lower surface first. -/
theorem twoCellEquiv_vcomp (x : Canon.TwoCell M N) (y : Canon.TwoCell N P) :
    twoCellEquiv M P (x.vcomp y) =
      Published2.TwoBordism.vcomp (twoCellEquiv M N x) (twoCellEquiv N P y) :=
  (isVComp_orientedSquareClass x y).eq_vcomp

end Published2.Links.ExtendedBordism
