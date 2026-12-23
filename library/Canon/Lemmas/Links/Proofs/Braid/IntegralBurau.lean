import Canon.Lemmas.Burau.FaithfulThree
import Canon.Published.Burau.IntegralBurau

/-!
# The integral Burau representation on three strands

The homomorphism `Burau.toSLThree` from the braid group on three strands to `SL(2, ℤ)` is given by
the matrices of the two generators. It is the case `m = 3` of the integral Burau representation
`Published.Burau.integralBurau m`, the reduced Burau representation at `t = -1`.
-/

namespace Published.Links.IntegralBurau

/-- **The integral Burau representation on three strands.** The homomorphism `Burau.toSLThree` is
`Published.Burau.integralBurau 3`. -/
theorem toSLThree_eq_integralBurau : Burau.toSLThree = Published.Burau.integralBurau 3 :=
  MonoidHom.ext fun g =>
    Subtype.ext (congrArg Units.val (Burau.map_atNegOne_reducedBurau g)).symm

end Published.Links.IntegralBurau
