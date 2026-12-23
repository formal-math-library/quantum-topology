/-
Zeros of the twisted equation through a collision are holomorphic in the discs.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsRegular
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EastCoefficients

/-!
# The equation in the discs of a split level

A split of a level of a model of a twisted curve is one of the model underneath.  The equation
through the collision is that of the twisted curve with the correction terms of the discs.  In the
discs nothing moves, so there its zeros are holomorphic, as those of the untwisted equation are.

## Main definitions

* `BorderedFloer.Isotopy.East.LevelSplit`: a split of a level.
* `BorderedFloer.Isotopy.East.LevelSplit.zero`: the terms of order zero.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.holomorphic_of_equation`: zeros are holomorphic in the
  discs.
-/

open scoped Manifold ContDiff ENNReal
open Set MeasureTheory HeegaardFloer StripCover FloerAnalysis BorderedFloer.Strips
open BorderedFloer.Strips.East

noncomputable section

namespace BorderedFloer.Isotopy.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A split of the level at `t₀` of a model of a twisted curve into two. -/
abbrev LevelSplit (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (t₀ : ℝ) :=
  Strips.East.LevelSplit M.toCurveModel t₀

namespace LevelSplit

variable {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)

/-- The terms of order zero with the offsets `δ`. -/
def zero (δ : Fin 2 → ℝ) (i : Fin M.cover.size) : TR.ZeroCoeff 1 (P × M.data.Parameter) :=
  fun x z => M.zero i x z + scalarEquiv.symm (S.term δ i x)

/-- Without offsets there is no term. -/
theorem zero_zero (i : Fin M.cover.size) : S.zero 0 i = M.zero i := by
  funext x z
  have h := congrFun (congrFun (Strips.East.LevelSplit.zero_zero S i) x) z
  rw [Strips.East.LevelSplit.zero, add_eq_left] at h
  rw [zero, h, add_zero]

variable {q : X}

/-- The chart of a disc is at east infinity. -/
theorem not_disjoint_chart (hq : q ∈ S.level) : ¬ Disjoint (M.cover.nbhd (S.chart q)) E :=
  not_disjoint_iff.2 ⟨q, (S.isMergeDisc hq).puncture.2.1, hq.1⟩

/-- **Zeros are holomorphic in the discs.**  Where the equation with offsets `δ` of a section
vanishes, the value times the exponential of the section is smooth and solves the Cauchy–Riemann
equation. -/
theorem holomorphic_of_equation {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hq : q ∈ S.level) {δ : Fin 2 → ℝ} (hδ : ‖δ‖ < S.innerRadius) {b : P × M.data.Parameter}
    (hb : b ∈ M.domain) (ξ : TR.StripSections 1 p)
    (heq : ∀ᵐ x ∂volume.restrict (openMergeRegion t₀ S.radius),
      TR.jetExpr (M.lead (S.chart q)) (S.zero δ (S.chart q)) x (b, CR.jet ξ x) = 0) :
    let U := fun x => S.value δ q x * Complex.exp (scalarEquiv (CR.rep ξ x))
    let O := openMergeRegion t₀ S.radius
    ContDiffOn ℝ ∞ U O ∧ ∀ x ∈ O, ∀ w : ℂ,
      fderiv ℝ U x (Complex.equivRealProdCLM (Complex.I * w)) =
        Complex.I * fderiv ℝ U x (Complex.equivRealProdCLM w) := by
  have hi := S.not_disjoint_chart hq
  refine Strips.East.LevelSplit.holomorphic_of_equation S hp hp' hq hδ hb ξ ?_
  rwa [← M.lead_of_east hi, show Strips.East.LevelSplit.zero S δ (S.chart q) =
    S.zero δ (S.chart q) from funext fun x => funext fun z => by
      rw [Strips.East.LevelSplit.zero, zero, M.zero_of_east hi]]

end LevelSplit

end BorderedFloer.Isotopy.East
