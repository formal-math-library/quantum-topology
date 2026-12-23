import Canon.Lemmas.Lie.HighestWeightCharacter.Height
import Canon.Published2.RootSystem.DualWeylVector

/-!
# The sum of the positive coroots

In the root system of a Lie algebra with non-degenerate Killing form the sum of the coroots of the
positive roots is twice the dual Weyl vector.

## Main results

* `Published2.Links.RootSystem.sumPosCoroot_eq`
-/

open Module LieAlgebra.IsKilling

namespace Published2.Links.RootSystem

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]

/-- The sum of the positive coroots of a base is twice its dual Weyl vector. -/
theorem sumPosCoroot_eq (b : (rootSystem H).Base) :
    sumPosCoroot H b = (2 : K) • Published2.RootSystem.dualWeylVector (rootSystem H) b :=
  (smul_inv_smul₀ (two_ne_zero (α := K)) _).symm

end Published2.Links.RootSystem
