import Canon.Lemmas.KashiwaraVergne.SolutionExists
import Canon.Lemmas.LieSuper.Duflo.Multiplicative

/-!
# A Kashiwara–Vergne solution whose Duflo function has the modified Bernoulli numbers

Over every field of characteristic zero there is a solution of the generalized
Kashiwara–Vergne problem, and the even coefficients, from degree two on, of each of its Duflo
functions are the modified Bernoulli numbers: `KV.exists_solution_modifiedBernoulli`. The
existence is the theorem of Alekseev and Torossian (`KV.exists_isSolution_tau`), and the
coefficients are read off from the Lie superalgebra `gl(1|1)`, on whose invariants the
Duflo-type map of the solution is multiplicative.
-/

namespace KV

/-- Over a field `k` of characteristic zero there are a tangential derivation `u` of the free
Lie algebra on `x`, `y` and a power series `a` such that `exp u (x + y) = ch(x, y)`, the series
`a` is a Duflo function of `exp u`, and the even coefficients of `a`, from degree two on, are
the modified Bernoulli numbers. -/
theorem exists_solution_modifiedBernoulli (k : Type*) [Field k] [CharZero k] :
    ∃ (u : tder k 2) (a : PowerSeries k),
      tanExp (u : Fin 2 → Ass k (Fin 2)) (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 0) (Ass.gen 1) ∧
        IsDufloFunction u a ∧
        ∀ m, Even m → 2 ≤ m →
          PowerSeries.coeff m a = algebraMap ℚ k (modifiedBernoulli m) := by
  obtain ⟨u, ⟨h1, a, h2⟩, -⟩ := exists_isSolution_tau k
  refine ⟨u, a, h1, h2, fun m hm hm2 => ?_⟩
  rw [eq_ratCast]
  exact LieSuper.Duflo.coeff_eq_modifiedBernoulli_of_mul a
    (fun W _ _ _ s x y hx hy => LieSuper.Duflo.dufloMapOf_mul s u h1 a h2 hx hy) hm hm2

end KV
