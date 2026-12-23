/-
The index that an end contributes, and terms of order zero given by paths of frames.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Multiplier
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Ends and their indices

The index of an operator on the half plane with marked points is a sum over its ends.  The
contribution of an end is the index of an operator that has this end alone, at infinity.

The ends of linearised equations are given by paths of frames `E θ`, `0 ≤ θ ≤ π`, of a real vector space:
`ζ` solves the equation with the term `i E⁻¹ E'` when `E ζ` solves `∂/∂τ + J ∂/∂θ` for the complex
structures `J = E i E⁻¹`.

## Main definitions

* `ScaledHalfPlane.endIndex T`: the index of the end with the term `T`.
* `ScaledHalfPlane.twistTerm E`: the term of a path of frames.
-/

open Set
open scoped ContDiff

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ}

/-- The index of an operator on the half plane whose only end is at infinity and has the term `T`. -/
def endIndex (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : ℤ :=
  (operator {-Complex.I} (fun _ => 1) (realBoundary d)
    fun z => Real.smoothTransition (‖z‖ - 1) • endTerm T z).toLinearMap.index

/-- The term `i E⁻¹ E'` of a path of frames. -/
def twistTerm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (E : ℝ → (Fin d → ℂ) →L[ℝ] W)
    (θ : ℝ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  Complex.I • (E θ).inverse.comp (derivWithin E (Icc 0 Real.pi) θ)

end ScaledHalfPlane

end
