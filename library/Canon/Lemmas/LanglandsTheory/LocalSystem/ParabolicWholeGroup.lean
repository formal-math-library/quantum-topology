import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Existence

/-!
# The whole group as a parabolic subgroup

An affine group of finite type over an algebraically closed field of characteristic zero has a
Borel subgroup, so the whole group is parabolic.

## Main results

* `LanglandsTheory.isParabolic_id_of_finiteType`.
-/

universe u

noncomputable section

namespace LanglandsTheory

/-- An affine group of finite type in characteristic zero is a parabolic subgroup of itself. -/
theorem isParabolic_id_of_finiteType (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] :
    HopfAlgebra.IsParabolic (BialgHom.id k H) := by
  obtain ⟨J, hJ⟩ := HopfAlgebra.exists_minimal_isSmoothConnected_isSolvable k H
  refine ⟨Function.surjective_id, J, hJ, fun x hx => ?_⟩
  obtain rfl : x = 0 := RingHom.mem_ker.1 hx
  exact zero_mem J

end LanglandsTheory

end
