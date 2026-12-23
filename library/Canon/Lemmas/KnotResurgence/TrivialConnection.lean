/-
Existence and uniqueness of the series of the trivial connection of a knot.
-/
import Canon.KnotResurgence.Asymptotics
import Canon.Lemmas.ColoredJones.TrivialMoment

/-!
# The series of the trivial connection and the Melvin–Morton expansion

The series of the trivial connection of a knot exists and is unique: it is the row of degree `0`
in the colour of the Melvin–Morton expansion in powers of `q - 1`, read at `q = e^h`.
-/

noncomputable section

open scoped Manifold Nat

namespace ColoredJones

open PowerSeries

/-- The series of the trivial connection built from the Melvin–Morton expansion. -/
def trivialConnectionSum
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : PowerSeries ℂ :=
  PowerSeries.mk fun k => ((∑ n ∈ Finset.range (k + 1),
    MelvinMorton.reducedExpansionCoeff K 0 n *
      PowerSeries.coeff k ((PowerSeries.exp ℚ - 1) ^ n) : ℚ) : ℂ)

/-- Every knot has a series of the trivial connection. -/
theorem isTrivialConnectionSeries_trivialConnectionSum
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsTrivialConnectionSeries K (trivialConnectionSum K) := fun k => by
  obtain ⟨P, hP0, hP⟩ := exists_momentPolynomial K k
  exact ⟨P, (PowerSeries.coeff_mk _ _).trans hP0.symm, hP⟩

/-- A knot has only one series of the trivial connection. -/
theorem IsTrivialConnectionSeries.eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {f g : PowerSeries ℂ} (hf : IsTrivialConnectionSeries K f)
    (hg : IsTrivialConnectionSeries K g) : f = g := by
  ext k
  obtain ⟨P, hP0, hP⟩ := hf k
  obtain ⟨Q, hQ0, hQ⟩ := hg k
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q
      (Set.Infinite.mono (s := Set.range fun N : ℕ => ((N + 1 : ℕ) : ℂ)) ?_
        (Set.infinite_range_of_injective fun a b hab => ?_))
    · rintro _ ⟨N, rfl⟩
      exact (hP (N + 1) (by omega)).trans (hQ (N + 1) (by omega)).symm
    · simpa using hab
  rw [hP0, hQ0, hPQ]

end ColoredJones

end
