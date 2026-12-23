import Canon.Lemmas.SeibergWitten.Spinor
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The first variation of the Chern-Simons-Dirac functional

In the frame model of `Canon/SeibergWitten/Monopole.lean` the perturbed Chern-Simons-Dirac
functional of a configuration `(ψ, A₀ + i a)` is one half of the integral of the density
`Re ⟨ψ, D_A ψ⟩ - ∑ k, a k * (F_A + F_{A₀} + 2 i η) (e (k+1), e (k+2)) / i`, the second term
being the three-form `(A - A₀) ∧ (F_A + F_{A₀} + 2 i η)` on the frame.

At every point the density is a cubic polynomial along a line `J + t K` of first-order jets, and its
derivative at `t = 0` is twice the scalar product of the Seiberg-Witten map at `J` with the value of
`K`, plus the divergence, for the volume of the frame, of the vector field with components `X i = Re
⟨ψ, c(e i) φ⟩ + (a × b) i` in the frame: the sum over `i` of the derivative of `X i` along `e i` and
of `(div e i) X i` (`FurtherProofs.DInvariant.SeibergWitten.chernSimonsDiracDensity_add_smul`).
This uses the formal self-adjointness of the Dirac operator, where the term `-(1/2) ψ (e i n) n` of
the connection is symmetric because the direction `n` of the field has constant length and the spin
connection of the frame contributes the divergences of the frame fields, the identity `Re ⟨ψ, (1/2)
c(i b) ψ⟩ = ⟨q(ψ), i b⟩`, and the fact that the curvature of the base gauge field does not depend on
the one-form.

On a compact Hausdorff manifold without boundary the divergence integrates to zero, so for
continuously differentiable configurations the derivative of the functional along a line is the
integral of the scalar product of the Seiberg-Witten map with the direction of the line
(`FurtherProofs.DInvariant.SeibergWitten.hasDerivAt_integral_chernSimonsDiracDensity`), and a
configuration at which all these derivatives vanish solves the Seiberg-Witten equations
(`FurtherProofs.DInvariant.SeibergWitten.ae_seibergWittenAt_eq_zero_of_integral_configurationPairing_eq_zero`).
-/

open scoped Manifold ContDiff

open Set Quaternion Manifold MeasureTheory Matrix

noncomputable section

namespace FurtherProofs.DInvariant.SeibergWitten

open _root_.SeibergWitten

section Pointwise

/-- The imaginary quaternion of a vector, as a continuous linear map. -/
def imQCLM : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    ({ toFun := imQ, map_add' := imQ_add, map_smul' := imQ_smul } : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ])

end Pointwise

end FurtherProofs.DInvariant.SeibergWitten
