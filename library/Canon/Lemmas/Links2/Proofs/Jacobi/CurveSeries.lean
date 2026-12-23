/-
The series of configuration space integrals of a closed curve at the curve of a knot.
-/
import Canon.Lemmas.Jacobi.Universality.Series

/-!
# Configuration space integrals of a closed curve

The proofs about the universality of the configuration space integrals define their series, and the
series corrected by the anomaly, for every map of the line to space.  At the curves that parametrise
knots these are the official series of the knot, with real coefficients.

## Main results

* `Published2.Links.CurveSeries.curveSeries_eq`: the series `Z_CS(K)`.
* `Published2.Links.CurveSeries.correctedCurveSeries_eq`: the corrected series
  `Z_CS(K) exp (-I(K; θ) α / 2)`.
-/

open scoped Manifold

namespace Published2.Links.CurveSeries

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- For every knot `K`, the series of configuration space integrals that the proofs attach to the
curve of `K` is the official series `Z_CS(K)` with real coefficients. -/
theorem curveSeries_eq :
    Jacobi.Universality.curveSeries (K 0) = Jacobi.knotConfigurationSeries ℝ K :=
  rfl

/-- For every knot `K`, the series corrected by the anomaly that the proofs attach to the curve of
`K` is the official corrected series of `K` with real coefficients. -/
theorem correctedCurveSeries_eq :
    Jacobi.Universality.correctedCurveSeries (K 0) = Jacobi.anomalyCorrectedSeries ℝ K :=
  rfl

end Published2.Links.CurveSeries
