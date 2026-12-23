/-
The bounds on the discs of a long neck.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# The bounds on the discs of a long neck

What the confinement of the discs of a long neck takes from the energy: for discs of given ends,
index and multiplicities the area is bounded, the sum in the torus lifts to a function of small
Dirichlet integral, and off boundedly many small squares one point is inside `‖ζ‖ < t ^ 3`, with
the sum near the cross.

## Main definitions

* `FloerAnalysis.Stab.StabSetup.HasNeckBounds`: these bounds, for all short parameters.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- The bounds: for two generators and multiplicities `k` at the basepoints there is a bound `M`
for the area such that, for every `δ` and `ε`, the discs of index at most one of the models of
small parameter have lifts of the sum with Dirichlet integral below `ε` and are split, with the
sum near the cross, farther than `δ` from twice as many times as the multiplicity at the
basepoint of the setup. -/
def StabSetup.HasNeckBounds (S : StabSetup D A J) : Prop :=
  ∀ (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ) (O : Set (SymmetricProductSpace D.Surface D.d)),
    (∀ e ∈ crossNbhd (3 / 2), χ e = 1) → IsOpen O → (∀ ξ ∈ S.crossings, ξ ∈ O) →
    ∀ (x y : D.Generator) (k : Fin D.k → ℕ), ∃ M : ℕ, ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ),
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
      (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
      (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
      IsNeckModel S B K χ O t c hc hdis β A' J' Θ →
      ∀ (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) (μ : ℤ),
        IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
        (∀ i, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w i)) φ (k i)) →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 φ,
        (∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip, ENNReal.ofReal
          (areaDensity A'.metric (stripForm u ∘ Complex.equivRealProdCLM) z)) ≤ K * M ∧
        (∃ (F : ℝ × ℝ → ℂ) (E : Set (ℝ × ℝ)),
          ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ) ∧ E.Finite ∧ E ⊆ Pinch.openStrip ∧
          ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ) ∧
          (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F z) =
            torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u z)) ∧
          (∀ s, (F (0, s)).re = 0) ∧ (∀ s, (F (1, s)).im = 0) ∧
          (∃ b : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F z‖ ≤ b) ∧
          ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F z) ≤ ENNReal.ofReal ε) ∧
        ∃ Z : Fin (2 * k S.index) → ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          (∀ i, δ < dist z (Z i)) →
          stripForm u z ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
            (isOpen_innerSide c S.coord (t ^ 3))
            (disjoint_outerPiece_innerSide c S.coord _)).target ∧
          torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u z) ∈
            crossNbhd (1 / 2)

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
