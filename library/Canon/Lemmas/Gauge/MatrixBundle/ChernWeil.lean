/-
Chern–Weil on bundles by transition functions: the second Chern number of a connection does not
depend on the connection.
-/
import Canon.Gauge.MatrixBundle.FourManifold
import Canon.Lemmas.Gauge.MatrixBundle.ChernWeilTransgression

/-!
# The second Chern number

By Chern–Weil every connection of a bundle of second Chern number `k` integrates `tr (F ∧ F)` to
`8π² k`, so the number is unique.

## Main results

* `Gauge.MatrixBundle.HasSecondChernNumber.integral_eq`: the integral is `8π²` times the second
  Chern number.
* `Gauge.MatrixBundle.HasSecondChernNumber.unique`: the number is unique.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

universe w

namespace Gauge.MatrixBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : ℕ}
  {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}

/-- For every connection of a bundle of second Chern number `k` the integral of `tr (F ∧ F)` is
`8π² k`. -/
theorem HasSecondChernNumber.integral_eq [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡 4) M} {k : ℤ} (hk : P.HasSecondChernNumber o k)
    (A : P.Connection) :
    Manifold.integral (𝓡 4) o A.traceFormSq = 8 * Real.pi ^ 2 * k := by
  obtain ⟨A₀, h⟩ := hk
  rw [← h, Connection.integral_traceFormSq_eq A A₀ o]

/-- The second Chern number of a bundle is unique. -/
theorem HasSecondChernNumber.unique [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡 4) M} {k k' : ℤ} (hk : P.HasSecondChernNumber o k)
    (hk' : P.HasSecondChernNumber o k') : k = k' := by
  obtain ⟨A, hA⟩ := hk'
  have h := hk.integral_eq A
  rw [hA, mul_right_inj' (by positivity)] at h
  exact_mod_cast h.symm

end Gauge.MatrixBundle

end
