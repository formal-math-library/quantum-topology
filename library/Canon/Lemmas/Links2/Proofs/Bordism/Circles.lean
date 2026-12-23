/-
The circle and the disjoint unions of circles: the versions of the proofs and the official ones.
-/
import Canon.Bordism.Circle
import Canon.BraidRep.Basic
import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.Links2.Proofs.Bordism.Category
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Basic

/-!
# Disjoint unions of circles

The oriented circle of the proofs is the official one.  The proofs build the disjoint union of `n`
circles by adding a circle on the right, the official tensor power `circle ^ ⊗ n` adds one on the
left.  The equivalence of the two bordism categories carries one to the other, up to the
associativity of the disjoint union.

## Main results

* `Published2.Links.Bordism.ofOther_circleOrientation`, `Published2.Links.Bordism.ofOther_circle`:
  the oriented circles are equal.
* `Published2.Links.Bordism.toOfficial_circle`: the circles as objects of the bordism categories.
* `Published2.Links.Bordism.circlePowerIso`: the disjoint unions of `n` circles.
-/

open CategoryTheory MonoidalCategory
open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

namespace Published2.Links.Bordism

/-- The counterclockwise orientation of the circle is the same in the proofs and officially: the
exponential preserves both. -/
theorem ofOther_circleOrientation :
    Manifold.Orientation.ofOther Canon.TQFT.circleOrientation = Surface.circleOrientation :=
  Surface.eq_circleOrientation_of_preserves_circleExp
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 Canon.TQFT.isOrientationPreserving_circleExp)

/-- The oriented circle of the proofs is the official one. -/
theorem ofOther_circle : ofOther Canon.TQFT.circle = BordismB.circle :=
  congrArg (fun o => { carrier := Circle, orientation := o : BordismB.ClosedOrientedManifold 1 })
    ofOther_circleOrientation

/-- The circle as an object of the bordism category of the proofs is sent to the official one. -/
theorem toOfficial_circle : (toOfficial 1).obj Canon.Bord.circle = BordismB.circle :=
  ofOther_circle

/-- The disjoint union of `n` circles of the proofs is the official tensor power of the circle: the
isomorphism regroups the circles and keeps their order. -/
def circlePowerIso : ∀ n : ℕ, (toOfficial 1).obj (Canon.TQFT.circlePower n) ≅
    BraidRep.tensorPow BordismB.circle n
  | 0 => (Functor.Monoidal.εIso (toOfficial 1)).symm
  | n + 1 => (Functor.Monoidal.μIso (toOfficial 1) (Canon.TQFT.circlePower n)
      Canon.Bord.circle).symm ≪≫
        (circlePowerIso n ⊗ᵢ eqToIso ofOther_circle) ≪≫
          FrobeniusSchur.tensorPowShift BordismB.circle n

end Published2.Links.Bordism

end
