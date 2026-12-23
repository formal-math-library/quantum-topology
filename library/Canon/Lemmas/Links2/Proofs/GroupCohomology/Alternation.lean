import Canon.Lemmas.SingularHomology.Bounded.TupleCochain
import Canon.Published2.Alternation

/-!
# The alternation of real functions on tuples

The proofs on bounded cochains have an alternation operator on the real functions of `k + 1`
variables.  It is the official alternation operator with real values.
-/

namespace Published2.Links.GroupCohomology

/-- **The two alternation operators agree.**  On the real functions of `k + 1` variables in any set
`V`, the operator `TupleCochain.alternation` is the official alternation operator. -/
theorem alternation_eq (V : Type*) (k : ℕ) :
    TupleCochain.alternation V k = Published2.Alternation.alternation (V := ℝ) := by
  refine LinearMap.ext fun f => funext fun v => (TupleCochain.alternation_apply f v).trans ?_
  refine congrArg (((k + 1).factorial : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]

end Published2.Links.GroupCohomology
