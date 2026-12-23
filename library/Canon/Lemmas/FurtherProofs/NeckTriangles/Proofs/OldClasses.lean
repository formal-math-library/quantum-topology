/-
The classes of triangles and discs of the models of a stabilised triple.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TripleSetup

/-!
# The classes of a stabilised triple

A class of triangles of the model of a stabilised triple is the sum of a class of the triple and one
of the torus off the puncture, with a multiple of the surface added.  So its multiplicities on the
old piece are those of a class of the triple with a constant added, its index is the sum of the
indices, and the multiplicities in the regions of the torus can not all be large or all be small.

These properties of three marked circles are stated for all models at once.

## Main definitions

* `FurtherProofs.NeckTriangles.MarkedCircles.HasOldTriangles`: the classes of triangles.
* `FurtherProofs.NeckTriangles.MarkedCircles.HasOldDiscs`: the classes of discs.
* `FurtherProofs.NeckTriangles.HasLowTriangleBound`: a bound on the domains of low index.
-/

open Set Metric HeegaardFloer

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- The classes of triangles of the models come from the triples.  The multiplicities at the marked
points exceed those on the old piece at the centre by numbers `t i`, which are bounded above by the
function `b` of a bound below. -/
def MarkedCircles.HasOldTriangles (T : MarkedCircles) (b : ℕ → ℕ) : Prop :=
  ∀ {D : MultiDiagram 3} (_ : D.k = 1) {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2} {e e₁ e₂ : AngleTorus}
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
    {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2}
    {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
    (_ : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (_ : y'.1 = gluePoint (oldMap c) (y.1, newMap c e₁))
    (_ : v'.1 = gluePoint (oldMap c) (v.1, newMap c e₂))
    (ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v')
    {g : ModelSurface c → ℤ}
    (_ : HS.IsTriangleMultiplicities ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' g) {μ' : ℤ}
    (_ : IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' μ'),
    ∃ (ψ : D.TriClass x y v) (f : D.Surface → ℤ) (μ m : ℤ) (t : Fin T.size → ℤ),
      HS.IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2) ψ f ∧
      IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ μ ∧
      μ' = μ + 2 * m + T.triangleIndex e e₁ e₂ ∧
      (∀ p ∈ (oldMap c).source, p ∉ circleUnion D → g (oldMap c p) = f p + m) ∧
      (∀ i, g (newMap c (AngleTorus.proj (T.mark i))) = f (c.point 0) + m + t i) ∧
      ∀ K : ℕ, (∀ i, -(K : ℤ) ≤ t i) → ∀ i, t i ≤ b K

/-- The classes of discs of the models come from the triples, in the same way. -/
def MarkedCircles.HasOldDiscs (T : MarkedCircles) (b : ℕ → ℕ) : Prop :=
  ∀ {D : MultiDiagram 3} (_ : D.k = 1) {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {i j : Fin 3} (_ : i < j)
    {x y : D.Generator i j} {e e' : AngleTorus}
    {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    (_ : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (_ : y'.1 = gluePoint (oldMap c) (y.1, newMap c e'))
    (φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y') {g : ModelSurface c → ℤ}
    (_ : IsDomain (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' g) {μ' : ℤ}
    (_ : IsMaslovIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' μ'),
    ∃ (φ : D.DiscClass x y) (f : D.Surface → ℤ) (μ m : ℤ) (t : Fin T.size → ℤ),
      IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ ∧
      μ' = μ + 2 * m + T.discIndex i j e e' ∧
      (∀ p ∈ (oldMap c).source, p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) →
        g (oldMap c p) = f p + m) ∧
      (∀ a, g (newMap c (AngleTorus.proj (T.mark a))) = f (c.point 0) + m + t a) ∧
      ∀ K : ℕ, (∀ a, -(K : ℤ) ≤ t a) → ∀ a, t a ≤ b K

/-- Between selected generators, the domain of a class of triangles with a constant `m` added that
is nowhere negative is at most `N`, when the index of the class with what `m` adds to it is not
positive. -/
def HasLowTriangleBound (D : MultiDiagram 3) (V : ∀ i j, Set (D.Generator i j)) (N : ℕ) : Prop :=
  ∀ x ∈ V 0 1, ∀ y ∈ V 1 2, ∀ v ∈ V 0 2, ∀ (ψ : D.TriClass x y v) (f : D.Surface → ℤ) (μ m : ℤ),
    HS.IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2) ψ f →
    IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ μ →
    μ + 2 * m * D.k ≤ 0 → (∀ p ∉ circleUnion D, 0 ≤ f p + m) →
      ∀ p ∉ circleUnion D, f p + m ≤ (N : ℤ)

end FurtherProofs.NeckTriangles

end
