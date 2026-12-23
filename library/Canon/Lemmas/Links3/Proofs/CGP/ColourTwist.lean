/-
The twists of the colours of the unrolled quantum group.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.Eigen
import Canon.Bridge.Proofs.CGP.WeightModuleTensor

/-!
# The twists of the colours

The proofs name the twist of a weight module of the unrolled quantum group of `sl(2)`, a colour of a
ribbon, `Canon.UnrolledWeightModule.colourTwist`.  It is the official twist of the weight module,
under the isomorphism of the two categories of weight modules.
-/

open CategoryTheory QuantumGroup.UnrolledSl2

namespace Published3.Links

variable {r : ℕ} [r.AtLeastTwo]

/-- **The twist of a colour** is the image of the official twist of the weight module.  Every colour
is the image of a weight module. -/
theorem colourTwist_eq_map_twist (X : WeightModuleB r) :
    Canon.UnrolledWeightModule.colourTwist r ((CGP.Bridge.toOtherModule r).obj X) =
      (CGP.Bridge.toOtherModule r).map ((WeightModuleB.twist r).hom.app X) :=
  (CGP.Bridge.map_twist X).symm

end Published3.Links
