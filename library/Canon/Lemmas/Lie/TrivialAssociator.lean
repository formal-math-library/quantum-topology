import Canon.Lemmas.Lie.Cabling
import Canon.Lemmas.Lie.LegPair

/-!
# The trivial associator of a Lie algebra with the zero tensor

For the zero tensor `t = 0` of a Lie algebra `g`, the series `exp(ℏ t / 2)` is `1`, and the
constant series `1` in `U(g)^{⊗ 3}[[ℏ]]` is an associator of `(g, 0)`
(`LieAlgebra.isAlgAssociator_zero_one`).
-/

namespace LieAlgebra

universe u v

variable (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The series `1` is an associator of `(g, 0)`. -/
theorem isAlgAssociator_zero_one : IsAlgAssociator k g 0 1 where
  invariant d := by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  coeff_zero := by simp
  counit i := by simp
  mul_swap := by simp
  swap_mul := by simp
  pentagon := by simp
  hexagon := by simp [UniversalEnvelopingAlgebra.expHalf_zero]

end LieAlgebra
