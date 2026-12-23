import Canon.Lemmas.InvariantTheory.AlternatingTrace
import Canon.Lemmas.Links.Proofs.InvariantTheory.PermTrace

/-!
# The alternating sum of trace monomials

For a function `t` on a monoid with `t (a * b) = t (b * a)` and labels on a finite type,
`InvariantTheory.altTrace` is the alternating sum of the trace monomials of all permutations, and
`TraceAlgebra.fundamentalTraceIdentity` is this sum on `n + 1` points in the free trace ring. Each
determines the other: the second is the case of the universal trace, and every other case on a
nonempty type is a value of it.

## Main results

* `Published.Links.AltTrace.altTrace_eq_specialize`: the alternating sum of any `t` is a value of
  `TraceAlgebra.fundamentalTraceIdentity`.
* `Published.Links.AltTrace.fundamentalTraceIdentity_eq_altTrace`: this polynomial is the
  alternating sum of the universal trace.
-/

noncomputable section

namespace Published.Links.AltTrace

open Equiv InvariantTheory TraceAlgebra PermTrace

variable {R I : Type*} [CommRing R]

/-- The alternating sum on any number of points, in the free trace ring. -/
theorem traceIdentity_eq_altTrace (m : ℕ) (Y : Fin m → FreeAlgebra (TraceAlgebra R I) I) :
    traceIdentity m Y = altTrace (TraceAlgebra.trace R I) trace_mul_comm Y :=
  Finset.sum_congr rfl fun σ _ => by rw [permPhi_eq_permTrace, zsmul_eq_mul]

/-- **The alternating sum of the universal trace**: for all labels,
`TraceAlgebra.fundamentalTraceIdentity` is `InvariantTheory.altTrace` for the trace
`TraceAlgebra.trace`. -/
theorem fundamentalTraceIdentity_eq_altTrace (n : ℕ)
    (Y : Fin (n + 1) → FreeAlgebra (TraceAlgebra R I) I) :
    fundamentalTraceIdentity n Y = altTrace (TraceAlgebra.trace R I) trace_mul_comm Y :=
  traceIdentity_eq_altTrace (n + 1) Y

variable {M A : Type*} [Monoid M] [CommRing A] [Algebra R A] [Fintype I] [DecidableEq I]

/-- **Every alternating sum is a value of the universal one**: for every function `t` with
`t (a * b) = t (b * a)` and every numbering of the points, `InvariantTheory.altTrace` is the
specialisation of `TraceAlgebra.fundamentalTraceIdentity` at the letters. -/
theorem altTrace_eq_specialize {n : ℕ} (e : I ≃ Fin (n + 1)) (t : M → A)
    (ht : ∀ a b, t (a * b) = t (b * a)) (x : I → M) :
    altTrace t ht x = specialize R t ht x
      (fundamentalTraceIdentity n fun i => FreeAlgebra.ι _ (e.symm i)) := by
  rw [fundamentalTraceIdentity, traceIdentity, map_sum]
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  rw [map_zsmul, zsmul_eq_mul, Perm.sign_permCongr, permTrace_eq_specialize (R := R) e]

/-- On no points the alternating sum is `1`. This is the only case that
`TraceAlgebra.fundamentalTraceIdentity`, which has at least one point, does not cover. -/
theorem altTrace_of_isEmpty [IsEmpty I] (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a))
    (x : I → M) : altTrace t ht x = 1 := by
  have : IsEmpty (Cycles (1 : Perm I)) := ⟨fun q => q.inductionOn fun a => isEmptyElim a⟩
  rw [altTrace, Fintype.sum_unique, show (default : Perm I) = 1 from rfl, permTrace]
  simp

end Published.Links.AltTrace
