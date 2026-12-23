/-
The coefficients of a model of a twisted curve at east infinity.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Model

/-!
# The coefficients at east infinity

In the charts that meet the punctures at east infinity nothing moves: there the equation of the maps
near a twisted curve is that of the maps near a curve.

## Main results

* `BorderedFloer.Isotopy.CurveModel.lead_of_east`,
  `BorderedFloer.Isotopy.CurveModel.zero_of_east`: the coefficients there.
-/

open scoped Manifold
open HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {i : Fin M.cover.size}
  (hi : ¬ Disjoint (M.cover.nbhd i) E)
include hi

/-- In a chart at east infinity the leading coefficient is that of the maps near a curve. -/
theorem lead_of_east : M.lead i = M.toCurveModel.lead i := by
  rw [lead, Strips.CurveModel.lead, if_neg hi, if_neg hi]

/-- So is the term of order zero. -/
theorem zero_of_east : M.zero i = M.toCurveModel.zero i := by
  rw [zero, Strips.CurveModel.zero, if_neg hi, if_neg hi]

end BorderedFloer.Isotopy.CurveModel
