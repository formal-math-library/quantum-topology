import Canon.Lemmas.Links3.Goldman.SpecialLinearTrace
import Canon.Published3.Goldman.TraceVariation
import Canon.Published3.Goldman.TwistCocycle

/-!
# Twist cocycles for the trace

For representations in `SL(2, ℂ)` and the trace, the twist cocycles are described by matrices.

## Main results

* `Published3.isTwistCocycle_trace_iff`: the twist cocycles for the trace.
-/

open Matrix
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace Published3

open SpecialLinear

attribute [local instance] chartedSpace lieGroup

/-- **The twist cocycles for the trace** on `SL(2, ℂ)`: the real part of the cup product with every
cocycle `v` is that of `tr (F v(α))`, where `F` is the variation of the trace. -/
theorem isTwistCocycle_trace_iff {π : Type*} [Group π] {g : ℕ} {a b : Fin g → π}
    {φ : π →* SL(2, ℂ)} {α : π} {u : π → GroupLieAlgebra 𝓘(ℝ, Traceless) SL(2, ℂ)} :
    IsTwistCocycle traceForm realTrace a b φ α u ↔ IsSurfaceGenerators a b ∧
      (∀ x y, toMatrix (u (x * y)) = toMatrix (u x) + (φ x).1 * toMatrix (u y) * (φ x)⁻¹.1) ∧
        ∀ v : π → GroupLieAlgebra 𝓘(ℝ, Traceless) SL(2, ℂ), (∀ x y, toMatrix (v (x * y)) =
            toMatrix (v x) + (φ x).1 * toMatrix (v y) * (φ x)⁻¹.1) →
          (Finsupp.linearCombination ℤ (fun xy => (toMatrix (v xy.1) *
            ((φ xy.1).1 * toMatrix (u xy.2) * (φ xy.1)⁻¹.1)).trace)
              (surfaceFundamentalCycle a b)).re =
            ((traceVariation (φ α)).1 * toMatrix (v α)).trace.re := by
  refine and_congr_right' (and_congr cocycle_iff (forall_congr' fun v =>
    imp_congr cocycle_iff ?_))
  have h : (toMatrix (v α)).trace = 0 := Subtype.prop (p := (· ∈ Traceless)) (v α)
  have h1 : ((traceVariation (φ α)).1 * toMatrix (v α)).trace =
      ((φ α).1 * toMatrix (v α)).trace := by
    show (((φ α).1 - ((φ α).1.trace / Fintype.card (Fin 2)) • 1) * toMatrix (v α)).trace = _
    rw [sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, h, smul_zero, sub_zero]
  rw [cupPairing_traceForm, h1]
  exact (congrArg (_ = ·) (equivariantDifferential_realTrace (φ α) (v α))).to_iff.trans
    (mul_right_inj' two_ne_zero)

end Published3
