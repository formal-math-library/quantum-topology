/-
The cubic density of a matrix-valued map of the half-space as a value of `Tr (M⁻¹ dM)³`.
-/
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Links3.Proofs.LieGroup.UnitsForms
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedDensity

/-!
# The cubic density

For a map `M` of the coordinates `(z, t)` to matrices of determinant one,
`VolumeConjecture.Expansion.cubicDensity` is the coefficient of `dx dy dt` in `-1/6 tr (M⁻¹ dM)³`.

## Main results

* `Published3.Links.CubicDensity.cubicDensity_eq_traceCubeForm`
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open VolumeConjecture.Expansion

namespace Published3.Links.CubicDensity

variable {n : ℕ} {g : ℂ × ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ} {x : ℂ × ℝ}

/-- For a matrix of determinant one the product of the adjugate and the derivative is the value of
`g⁻¹ dg`. -/
theorem leftLog_eq_pullbackMaurerCartan (h : (g x : Matrix (Fin n) (Fin n) ℂ).det = 1)
    (v : ℂ × ℝ) : leftLog (fun y => (g y : Matrix (Fin n) (Fin n) ℂ)) x v =
      pullbackMaurerCartan 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x ![v] := by
  refine Eq.trans ?_ (UnitsForms.pullbackMaurerCartan_eq_mul_fderiv g x v).symm
  exact congrArg (· * fderiv ℝ (fun y => (g y : Matrix (Fin n) (Fin n) ℂ)) x v)
    (adjugate_eq_of_mul_eq_one h (Units.inv_mul (g x)))

/-- **The cubic density** of a map to the matrices of determinant one is `-1/6` times the value of
`tr (g⁻¹ dg)³` on the three coordinate vectors. -/
theorem cubicDensity_eq_traceCubeForm (h : (g x : Matrix (Fin n) (Fin n) ℂ).det = 1) :
    cubicDensity (fun y => (g y : Matrix (Fin n) (Fin n) ℂ)) x =
      -(1 / 6) * traceCubeForm 𝓘(ℝ, ℂ × ℝ) (Gauge.traceCLM n) g x
        ![(1, 0), (Complex.I, 0), (0, 1)] := by
  have e := traceCubeForm_apply_of_trace (J := 𝓘(ℝ, ℂ × ℝ)) Gauge.traceCLM_mul_comm g x
    ((1, 0) : ℂ × ℝ) ((Complex.I, 0) : ℂ × ℝ) ((0, 1) : ℂ × ℝ)
  simp only [Gauge.traceCLM_apply, Complex.real_smul] at e
  refine Eq.trans ?_ (congrArg (-(1 / 6 : ℂ) * ·) e.symm)
  simp only [cubicDensity, alternatedTrace, leftLog_eq_pullbackMaurerCartan h]
  push_cast
  ring

end Published3.Links.CubicDensity
