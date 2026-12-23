import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Reduction
import Canon.Published2.FixedPointStructure

/-!
# Rotation fixed points

The proofs use objects with a homotopy fixed point of the rotation group,
`FusionFieldTheory.HasRotationFixedPoint`. Officially, an object has the structure of a homotopy
fixed point of any group that acts on framed field theories through the orthogonal group.

## Main results

* `Published2.Links.FixedPointStructure.hasRotationFixedPoint_iff`: for the inclusion of the
  rotation group in the orthogonal group the two notions agree.
-/

open CategoryTheory HigherCat HigherBord
open Published2.FixedPointStructure (HasFixedPointStructure)

namespace Published2.Links.FixedPointStructure

/-- **Rotation fixed points are the fixed point structures of the rotation group**, for every object
of every symmetric monoidal `n`-fold Segal space. -/
theorem hasRotationFixedPoint_iff {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {x : (A.obj (1 : ℕ)).Obj} :
    FusionFieldTheory.HasRotationFixedPoint A x ↔
      HasFixedPointStructure A (Matrix.rotationGroup.inclusion n) x :=
  Iff.rfl

end Published2.Links.FixedPointStructure
