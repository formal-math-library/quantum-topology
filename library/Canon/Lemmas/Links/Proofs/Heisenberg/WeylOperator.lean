import Canon.Lemmas.Analysis.WeylSystem.Schrodinger
import Canon.Published.Heisenberg.WeylOperator

/-!
# The two normalisations of the Weyl operators

The operator `WeylSystem.schrodinger (a, s)` on `L²(ℝ^I)` is `exp (i (a · X + s · P))`, where `X i`
multiplies by `x i` and `P i = -i ∂/∂x i`. The operator `Published.Heisenberg.weylOperator p q` is
`exp (2πi (p · D + q · X))`, where `D i = P i / 2π`. So the two families consist of the same
operators, with `p = s` and `q = a / 2π`.

## Main results

* `Published.Links.Heisenberg.schrodinger_eq_weylOperator`: each operator of the first family as one
  of the second.
* `Published.Links.Heisenberg.weylOperator_eq_schrodinger`: the converse.
-/

open Real

namespace Published.Links.Heisenberg

variable {I : Type*} [Fintype I]

/-- **Weyl operators.** The operator `Published.Heisenberg.weylOperator p q` is the operator
`WeylSystem.schrodinger (2πq, p)`, for all points `(p, q)` of the phase space. -/
theorem weylOperator_eq_schrodinger (p q : I → ℝ) :
    Published.Heisenberg.weylOperator p q = WeylSystem.schrodinger ((2 * π) • q, p) := by
  have h : Circle.exp.comp ⟨fun x => 2 * π * (q ⬝ᵥ x) + π * (p ⬝ᵥ q), by fun_prop⟩ =
      WeylSystem.schrodingerPhase ((2 * π) • q, p) := by
    ext x : 1
    refine congrArg Circle.exp ?_
    simp only [ContinuousMap.coe_mk, smul_dotProduct, smul_eq_mul, dotProduct_comm p q]
    ring
  ext f : 1
  exact congrArg (fun g => MeasureTheory.Lp.circleMul g (Schrodinger.translation p f)) h

/-- **Weyl operators.** The operator `WeylSystem.schrodinger (a, s)` is the operator
`Published.Heisenberg.weylOperator s (a / 2π)`, for all pairs `(a, s)`. -/
theorem schrodinger_eq_weylOperator (u : (I → ℝ) × (I → ℝ)) :
    WeylSystem.schrodinger u = Published.Heisenberg.weylOperator u.2 ((2 * π)⁻¹ • u.1) := by
  rw [weylOperator_eq_schrodinger, smul_inv_smul₀ two_pi_pos.ne']

end Published.Links.Heisenberg
