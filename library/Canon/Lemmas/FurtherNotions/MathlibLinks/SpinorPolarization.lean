import Canon.SeibergWitten.Spinor
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The polarised quadratic map of spinors

The polarisation of the quadratic map of Seiberg-Witten theory is half of Mathlib's
`QuadraticMap.polar`, which does not divide by two.

## Main results

* `FurtherNotions.quadraticPolar_eq_polar`: that comparison.
-/

open Quaternion SeibergWitten

namespace FurtherNotions

/-- The polarised quadratic map is half of `QuadraticMap.polar`. -/
theorem quadraticPolar_eq_polar (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar n ψ φ v = (1 / 2) * QuadraticMap.polar (quadratic n · v) ψ φ := by
  apply Complex.ext <;>
  · simp [quadraticPolar, QuadraticMap.polar, quadratic, spinorInner, clifford, spinorSMul]
    ring

end FurtherNotions
