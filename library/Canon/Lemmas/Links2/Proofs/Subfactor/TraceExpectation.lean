/-
The conditional expectations chosen for von Neumann algebras are the official trace-preserving ones.
-/
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Lemmas.Subfactor.TraceExpectationChoice
import Canon.Lemmas.VonNeumann.TracePositive

/-!
# Trace-preserving conditional expectations of von Neumann algebras

For von Neumann algebras `N ≤ M` on a Hilbert space and a trace of `M`, the proofs work with one
map `VonNeumannAlgebra.traceExpectation`, chosen by its values. A map is an official
trace-preserving conditional expectation of `M` onto `N` exactly when it has these values on `M`.

## Main results

* `Published2.Links.TraceExpectation.isTraceExpectation_iff_eqOn`
* `Published2.Links.TraceExpectation.isTraceExpectation_iff_traceExpectation`
-/

open Subfactor

namespace Published2.Links.TraceExpectation

/-- A map is a trace-preserving conditional expectation exactly when it agrees on the larger
algebra with a given one. -/
theorem isTraceExpectation_iff_eqOn {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {tr : B →ₗ[ℂ] ℂ} {S R : StarSubalgebra ℂ B} {E E' : B → B}
    (hE : IsTraceExpectation tr S R E) :
    IsTraceExpectation tr S R E' ↔ Set.EqOn E' E R := by
  refine ⟨fun h x hx => h.apply_eq_of_forall_tr_mul hx (hE.apply_mem x hx).1 (hE.apply_mem x hx).2,
    fun h => ⟨hE.le, fun x hx => ?_, hE.tr_mul_comm, hE.tr_star_mul_self_pos⟩⟩
  rw [h hx]
  exact hE.apply_mem x hx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- The map chosen in the proofs for von Neumann algebras `N ≤ M` and a trace of `M` is an official
trace-preserving conditional expectation. -/
theorem isTraceExpectation_traceExpectation (hτ : M.IsTrace tr) (hNM : N ≤ M) :
    IsTraceExpectation tr N.toStarSubalgebra M.toStarSubalgebra
      (VonNeumannAlgebra.traceExpectation N tr) where
  le := hNM
  apply_mem x hx := by
    have hm := hτ.traceExpectation_mem hNM hx
    refine ⟨hm, fun z hz => ?_⟩
    rw [hτ.mul_comm (hNM hz) (hNM hm), hτ.traceExpectation_mul hNM hx hz, hτ.mul_comm hx (hNM hz)]
  tr_mul_comm a ha b hb := hτ.mul_comm ha hb
  tr_star_mul_self_pos y hy hne := hτ.exists_pos_eq_star_mul_self hy hne

/-- **The official trace-preserving conditional expectations of a von Neumann algebra `M` onto a
von Neumann subalgebra `N`** are the maps that agree on `M` with the one chosen in the proofs. -/
theorem isTraceExpectation_iff_traceExpectation (hτ : M.IsTrace tr) (hNM : N ≤ M)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} :
    IsTraceExpectation tr N.toStarSubalgebra M.toStarSubalgebra E ↔
      Set.EqOn E (VonNeumannAlgebra.traceExpectation N tr) M :=
  isTraceExpectation_iff_eqOn (isTraceExpectation_traceExpectation hτ hNM)

end Published2.Links.TraceExpectation
