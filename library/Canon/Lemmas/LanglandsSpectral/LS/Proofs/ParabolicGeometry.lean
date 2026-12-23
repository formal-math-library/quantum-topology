import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth

/-!
# Parabolic subgroups are smooth

A parabolic subgroup is a closed subgroup of an affine algebraic group, hence of finite type and,
in characteristic zero, smooth.

## Main results

* `HopfAlgebra.IsParabolic.finiteType`: a parabolic subgroup is of finite type.
* `HopfAlgebra.IsParabolic.smooth`: a parabolic subgroup is smooth.
-/

universe u

noncomputable section

namespace HopfAlgebra.IsParabolic

variable {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- A parabolic subgroup is of finite type. -/
theorem finiteType (h : HopfAlgebra.IsParabolic π) : Algebra.FiniteType k H' :=
  Algebra.FiniteType.of_surjective (π : H →ₐ[k] H') h.1

/-- In characteristic zero a parabolic subgroup is smooth. -/
theorem smooth [CharZero k] (h : HopfAlgebra.IsParabolic π) : Algebra.Smooth k H' :=
  have := h.finiteType
  HopfAlgebra.smooth_of_charZero

end HopfAlgebra.IsParabolic

end
