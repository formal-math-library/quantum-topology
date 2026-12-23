/-
Two merging sheets at east infinity of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoublePair
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Model

/-!
# Two merging sheets of a twisted curve

At east infinity nothing moves, so the pairs of discs there are those of the untwisted model.

## Main definitions

* `BorderedFloer.Isotopy.East.DoublePair`: the pairs of discs of a model of twisted maps.
-/

open HeegaardFloer
open scoped Manifold

noncomputable section

namespace BorderedFloer.Isotopy.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A pair of merging sheets in a model of twisted maps. -/
abbrev DoublePair (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (t₀ : ℝ) :=
  Strips.East.DoublePair M.toCurveModel t₀

end BorderedFloer.Isotopy.East
