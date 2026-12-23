/-
Matched zeros of the equations of twisted curves at two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZero
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoublePair
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ZeroPerturbation

/-!
# Matched zeros at two merging sheets of a twisted curve

A zero at two merging sheets consists of two small positive numbers, a parameter and a family of
sections at which the equations of twisted curves with the terms of the sheets hold and whose
constants match.  These are the unknowns from which the glued twisted curves are made.

## Main definitions

* `BorderedFloer.Isotopy.East.DoublePair.SolvesEquations`: the equations.
* `BorderedFloer.Isotopy.East.DoublePair.IsMatchedZero`: the zeros.
* `BorderedFloer.Isotopy.East.DoublePair.zeroSet`: the zeros and the points without merging.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- The equations with the terms of the two sheets hold almost everywhere where the cut-off
functions are not zero. -/
def SolvesEquations (s : ℝ × ℝ)
    (z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) : Prop :=
  ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
    M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
    TR.jetExpr (M.lead i) (M.zero i) x
        (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) +
      scalarEquiv.symm (D.chartTerm s z.2 i x) = 0

/-- Two small positive numbers and a point at which the equations hold and the constants match. -/
structure IsMatchedZero (s : ℝ × ℝ)
    (z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) : Prop where
  /-- The numbers are small. -/
  small : 0 < s.1 ∧ 0 < s.2 ∧ 8 * s.1 < D.gluingRadius ∧ 8 * s.2 < D.gluingRadius
  /-- The parameter is regular. -/
  regular : z.1 ∈ M.domain ∧ M.data.IsRegular z.1.2
  /-- Its projection keeps the interior inside the strip. -/
  re_mem : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform z.1.2 q).re ∈ Ioo (0 : ℝ) 1
  /-- The constants match. -/
  matched : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
    D.matchValue z.2
  /-- The equations hold. -/
  solves : D.SolvesEquations hv hbd s z

/-- The matched zeros and, without merging, all points. -/
def zeroSet : Set ((ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) :=
  {a | a.1 = 0 ∨ D.IsMatchedZero hv hbd a.1 a.2}

/-- Without merging the equations are those of the model. -/
theorem solvesEquations_zero_iff
    {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)} :
    D.SolvesEquations hv hbd 0 z ↔ M.SolvesEquations hv hbd z := by
  simp [SolvesEquations, CurveModel.SolvesEquations,
    Strips.East.DoublePair.chartTerm_zero]

end BorderedFloer.Isotopy.East.DoublePair
