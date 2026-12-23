import Canon.Published2.Puiseux
import Mathlib.Analysis.Analytic.Constructions

/-!
# The Puiseux roots of a smooth curve with vertical tangent

* `Published2.Puiseux.RootSystem.squareRoot`: the roots `± t` of `y² = x` over `x = t²`.
-/

open Filter Topology

namespace Published2.Puiseux.RootSystem

/-- The roots `± t` of `y² = x` over `x = t²`. -/
noncomputable def squareRoot : RootSystem 2 where
  denominator := 2
  denominator_pos := two_pos
  root i t := (-1) ^ (i : ℕ) * t
  analyticAt_root i := by fun_prop
  eventually_ne {i j} h := by
    filter_upwards [self_mem_nhdsWithin] with t ht e
    have h1 := mul_right_cancel₀ ht e
    fin_cases i <;> fin_cases j <;> first | exact h rfl | norm_num at h1
  monodromy := Equiv.swap 0 1
  root_monodromy i := .of_forall fun t ↦ by
    rw [show (2 * Real.pi / (2 : ℕ) * Complex.I : ℂ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
    fin_cases i <;> simp

end Published2.Puiseux.RootSystem
