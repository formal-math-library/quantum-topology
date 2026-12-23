/-
The equations in the discs of a matched zero of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZeroDisc
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleZero
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EastCoefficients

/-!
# Matched zeros of twisted curves in the discs

In the discs of two merging sheets nothing moves, so there a family at which the equations of
twisted curves hold satisfies the equations of the two discs of the model underneath, and its
readings are holomorphic near their centres.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.SolvesEquations.hasDiscEquations`: the disc equations.
* `BorderedFloer.Isotopy.East.DoublePair.IsMatchedZero.differentiableOn_reading`: the readings.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

/-- The chart of a disc is at east infinity. -/
theorem not_disjoint_chart (D : DoublePair M t₀) (k : Bool) :
    ¬ Disjoint (M.cover.nbhd (D.chart k)) E :=
  not_disjoint_iff.2 ⟨_, (D.spec k).puncture.2.1, (D.spec k).puncture.1⟩

variable {D : DoublePair M t₀} [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {hv : IsStripMap v Pm Pp}
  {hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)}
  {s : ℝ × ℝ} {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}

/-- **The equations of the charts give those of the two discs.** -/
theorem SolvesEquations.hasDiscEquations (hp' : p ≠ ⊤) (h : D.SolvesEquations hv hbd s z) :
    D.HasDiscEquations s z.2 z.1 := fun k => by
  have hd := D.spec k
  have hOs : openMergeRegion t₀ D.radius ⊆ strip := fun x hx =>
    mem_strip_of_mem_mergeRegion hd.radius.2 (openMergeRegion_spec hx).1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hOs (h (D.chart k)),
    Strips.East.DoublePair.ae_jet_reading (hv := hv) (hbd := hbd) hp' z.2 k,
    ae_restrict_mem (isOpen_openMergeRegion t₀ D.radius).measurableSet] with x hx hj hxO
  obtain ⟨hxm, -⟩ := openMergeRegion_spec hxO
  have h1 := hx (M.mem_target ⟨hOs hxO, (hd.part x hxm).1⟩) (by
    rw [(hd.one x hxm).1]
    exact one_ne_zero)
  rwa [hj, D.chartTerm_chart, M.lead_of_east (D.not_disjoint_chart k),
    M.zero_of_east (D.not_disjoint_chart k)] at h1

/-- **The readings of a matched zero are holomorphic** on the inner disc. -/
theorem IsMatchedZero.differentiableOn_reading (h : D.IsMatchedZero hv hbd s z) (hp : 2 < p)
    (hp' : p ≠ ⊤) (k : Bool) : DifferentiableOn ℂ (D.reading z.2 k) (ball 0 D.cut.rIn) :=
  Strips.East.DoublePair.differentiableOn_reading h.regular.1 (h.solves.hasDiscEquations hp') hp hp'
    k

end BorderedFloer.Isotopy.East.DoublePair
