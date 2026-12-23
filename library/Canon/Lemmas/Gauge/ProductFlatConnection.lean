/-
The product connection of the trivial bundle of a group of units.
-/
import Canon.Gauge.FlatConnectionSpace
import Canon.Lemmas.Gauge.TrivialUnitsFormInChart

/-!
# The product connection

On the trivial bundle `B × Rˣ` of the units of a complete normed algebra `R` over a normed space
`B` the form `(u, w) ↦ a⁻¹ w` is a flat connection.

## Main statements

* `PrincipalBundle.isSmooth_productBundle`: the trivial bundle is smooth.
* `PrincipalBundle.productConnection_mem_flatConnections`: the product connection is flat.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace PrincipalBundle

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The trivial bundle of units over a normed space is smooth. -/
theorem isSmooth_productBundle :
    (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) :=
  ⟨contMDiff_proj_trivialUnits B R, exists_trivialization_trivialUnits B R,
    contMDiff_smul_trivialUnits B R⟩

/-- The product connection of the trivial bundle of units is flat. -/
theorem productConnection_mem_flatConnections :
    unitsForm (0 : B → B →L[ℝ] R) ∈
      (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) isSmooth_productBundle := by
  refine ⟨⟨contMDiff_unitsForm contDiff_const, unitsForm_smul 0, unitsForm_orbit 0⟩,
    fun p v w => ?_⟩
  have h := extDerivWithin_formInChart_unitsForm_add_lie (A := (0 : B → B →L[ℝ] R))
    (b := (p : B × Rˣ).1) (hasFDerivAt_const (0 : B →L[ℝ] R) _) (p : B × Rˣ).2 v w
  simp only [Pi.zero_apply, zero_apply, sub_self, zero_mul, mul_zero, add_zero] at h
  exact h

end PrincipalBundle
