/-
The Lie algebra of the special linear group of two by two matrices.
-/
import Canon.Lemmas.Gauge.SpecialLinearTwo
import Canon.LinearAlgebraicGroup.LieAlgebra
import Mathlib.Algebra.Lie.Classical

/-!
# The Lie algebra of the special linear group

The Lie algebra of `SL(2, ℂ)` consists of the matrices of trace zero.

## Main results

* `LinearAlgebraicGroup.lieAlgebra_range_toGL`
-/

open Matrix
open scoped Matrix.Norms.L2Operator

attribute [local instance] LieRing.ofAssociativeRing

namespace LinearAlgebraicGroup

/-- The Lie algebra of `SL(2, ℂ)` is `sl₂`. -/
theorem lieAlgebra_range_toGL :
    lieAlgebra (SpecialLinearGroup.toGL (n := Fin 2) (R := ℂ)).range =
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
  have h : matrices (SpecialLinearGroup.toGL (n := Fin 2) (R := ℂ)).range =
      MonoidHom.mker (detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ) := by
    ext A
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact s.2
    · exact fun hA => ⟨_, ⟨⟨A, hA⟩, rfl⟩, rfl⟩
  have h' : Gauge.lieAlgebra (matrices (SpecialLinearGroup.toGL (n := Fin 2) (R := ℂ)).range) =
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [h]
    exact Set.ext Gauge.mem_lieAlgebra_mker_det_fin_two_iff
  change LieSubalgebra.lieSpan ℂ (Matrix (Fin 2) (Fin 2) ℂ)
    (Gauge.lieAlgebra (matrices (SpecialLinearGroup.toGL (n := Fin 2) (R := ℂ)).range)) = _
  rw [h', LieSubalgebra.lieSpan_eq]

end LinearAlgebraicGroup
