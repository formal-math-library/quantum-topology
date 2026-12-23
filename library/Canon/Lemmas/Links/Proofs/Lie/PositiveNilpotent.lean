import Canon.Lemmas.Lie.ClassicalRMatrix.StandardPosition
import Canon.Published.Lie.PositiveNilpotent

/-!
# The sum of the positive root spaces

For a base of the root system of a semisimple Lie algebra, `LieAlgebra.posRootSpan` is the sum of
the root spaces of the positive roots as a linear subspace, and
`Published.Lie.positiveNilpotent` is the same sum as a subalgebra.

## Main results

* `Published.Links.PositiveNilpotent.toSubmodule_positiveNilpotent`: the subspace of the subalgebra
  is the sum of the root spaces.
-/

open LieAlgebra LieModule

namespace Published.Links.PositiveNilpotent

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- **The sum of the positive root spaces.** The subspace underlying the positive nilpotent
subalgebra `Published.Lie.positiveNilpotent` of a base is `LieAlgebra.posRootSpan` of the base. -/
theorem toSubmodule_positiveNilpotent (b : (IsKilling.rootSystem H).Base) :
    (Lie.positiveNilpotent b).toSubmodule = posRootSpan b :=
  rfl

end Published.Links.PositiveNilpotent
