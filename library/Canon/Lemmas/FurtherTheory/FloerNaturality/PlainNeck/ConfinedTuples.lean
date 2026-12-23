/-
Discs of the plain path of a long neck near the split tuples.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaInnerCharts

/-!
# Confined discs of a plain neck

The discs of the split path of a long neck, with no twist in it, cannot leave the tuples near the
split ones once the neck is long enough: either one point is in the torus, near the cross, and the
others keep a distance from the centre of the neck, or two points are in the neck and the torus,
with sum near the cross, and the others are those of a tuple near a crossing tuple.

## Main definitions

* `FurtherTheory.FloerNaturality.confinedTuples`: these tuples.
* `FurtherTheory.FloerNaturality.plainPath`: the split path on the model.
* `FurtherTheory.FloerNaturality.HasConfinedPlainDiscs S G`: the discs of index at most one between
  the generators of `G` take such values, for every long neck.
* `FurtherTheory.FloerNaturality.HasConfinedTwistedDiscs S G`: those of the twisted path of the
  model lie in the image of the map to the split model.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

open Classical in
/-- The tuples of the model of a long neck near the split ones: a point of the torus within `η` of
the cross and a tuple of the surface with no point within `2 r` of the centre, or two points inside
the unit circle of the neck with sum within `η` of the cross and the others those of a tuple of `O`
with a point at the centre. -/
def confinedTuples {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [Nonempty X] (c c₀ : BoundaryCoordinates X 1) (r l η : ℝ) (β : ℂ → ℝ) {d : ℕ}
    (O : Set (SymmetricProductSpace X d)) : Set (SymmetricProductSpace (ModelSurface c) (d + 1)) :=
  (fun p : SymmetricProductSpace X d × AngleTorus => gluePoint (oldMap c) (p.1, newMap c p.2)) ''
      (outerTuples c₀ r ×ˢ crossNbhd η) ∪
    {y | (points y).countP (· ∈ innerSide c c₀ 1) = 2 ∧
      SymmetricProductSpace.map (oldRetract c c₀ 1) y ∈
        (fun x => appendPoint (x, c₀.point 0)) '' O ∧
      torusSum (pinchMap c (neckFunction c₀ β l)) y ∈ crossNbhd η}

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- The split path of a long neck as a path of the model. -/
def plainPath (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (χ : AngleTorus → ℝ) (J : MinusContinuation.DiagramPath D) :
    MinusContinuation.DiagramPath (modelDiagram D c hc hdis) :=
  neckBasePath c χ J

/-- **The discs of a plain neck are confined**: there is a radius, for given open set `O` about the
crossing tuples, such that for every long neck the discs of index at most one of its split path
between the generators that come from `G` take their values near the split tuples.  The sum in the
torus is read by a cut-off of radius one, so that it is holomorphic in the unit disc. -/
def HasConfinedPlainDiscs (S : StabSetup D A J) (G : Set D.Generator) : Prop :=
  ∀ (χ : AngleTorus → ℝ), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ e, χ e ∈ Icc (0 : ℝ) 1) →
    (∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0) →
    (∀ e ∈ crossNbhd (3 / 2), χ e = 1) →
  ∀ (O : Set (SymmetricProductSpace D.Surface D.d)), IsOpen O → (∀ ξ ∈ S.crossings, ξ ∈ O) →
  ∀ (B : ℝ) (β : ℂ → ℝ), IsNeckCutoff β B 1 →
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)),
    IsShrunkCoordinate c S.coord l → c.point 0 = S.coord.point 0 →
    ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1) (μ : ℤ),
      IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) (plainPath c hc hdis χ J)
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 φ,
        ∀ z, u z ∈ confinedTuples c S.coord r l (7 / 8) β O

/-- **The discs of a twisted neck are confined**: every disc of index at most one of the model of a
long neck between the generators that come from `G` lies in the image of `Θ`. -/
def HasConfinedTwistedDiscs (S : StabSetup D A J) (G : Set D.Generator) : Prop :=
  ∀ (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ) (O : Set (SymmetricProductSpace D.Surface D.d)),
    (∀ e ∈ crossNbhd (3 / 2), χ e = 1) → IsOpen O → (∀ ξ ∈ S.crossings, ξ ∈ O) →
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
      (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
      (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
      IsNeckModel S B K χ O t c hc hdis β A' J' Θ →
      ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
          (modelGenerator hc hdis y).1) (μ : ℤ),
        IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
          (modelGenerator hc hdis y).1 φ,
          ∀ z, u z ∈ Θ.target

end FurtherTheory.FloerNaturality

end
