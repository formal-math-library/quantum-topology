/-
Short necks between the surface of a diagram and a torus with any complex structure.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.InnerChart
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedDiagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.NeckSquares

/-!
# Short necks

The stabilisation of a pointed diagram at a small disc is a neck of size `l` between its surface and
a torus with the coordinate circles.  It is read on the surface of the model: another structure of
the torus makes it a marked surface.  The paths that are compared are the complex structure where a
point is in a band of the neck and products where one point is inside and the others are outside;
nothing is asked of them on the tuples with more points inside.

## Main definitions

* `FurtherProofs.FloerNaturality.NeckPlace`: a disc off the circles and the basepoints.
* `FurtherProofs.FloerNaturality.NeckPlace.model`, `NeckPlace.generators`: the stabilised diagram.
* `FurtherProofs.FloerNaturality.IsTorusStructure`: structures of the torus.
* `FurtherProofs.FloerNaturality.IsNeckMarking`: the surface of the model with such a structure.
* `FurtherProofs.FloerNaturality.IsNeckData`: data with uniform metrics.
* `FurtherProofs.FloerNaturality.IsShortNeck`: the paths.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A set off the disc of a coordinate is off that of the coordinate divided by a size. -/
theorem disjoint_source_of_shrunk {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c c₀ : BoundaryCoordinates X 1} {l : ℝ} (hc : IsShrunkCoordinate c c₀ l)
    {T : Set X} (h : Disjoint (c₀.coord 0).source T) : Disjoint (c.coord 0).source T :=
  h.mono_left fun x hx => ((hc.mem_source x).1 hx).1

/-- A coordinate disc off the circles and the basepoints. -/
structure NeckPlace (D : PointedDiagram) where
  /-- The coordinate. -/
  coord : BoundaryCoordinates D.Surface 1
  /-- Its image is the disc of radius four. -/
  target : (coord.coord 0).target = ball 0 4
  /-- The disc misses the circles and the basepoints. -/
  disjoint : Disjoint (coord.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)

variable {D : PointedDiagram} (N : NeckPlace D) {c : BoundaryCoordinates D.Surface 1} {l : ℝ}
  (hc : IsShrunkCoordinate c N.coord l)

/-- The stabilised diagram with the coordinate circles of the torus, for a neck of size `l`. -/
abbrev NeckPlace.model : PointedDiagram :=
  modelDiagram D c hc.target (disjoint_source_of_shrunk hc N.disjoint)

/-- Its generators over those in `S`. -/
def NeckPlace.generators (S : Set D.Generator) : Set (N.model hc).Generator :=
  modelGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) '' S

/-- A complex structure of the torus that is compatible with the orientation and is the standard one
on the disc at the puncture. -/
structure IsTorusStructure (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) : Prop where
  /-- It is a smooth almost complex structure. -/
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, ℂ) fun _ => P
  /-- It is compatible with the orientation. -/
  pos : ∀ (y : AngleTorus) (u : ℂ), u ≠ 0 → 0 < ((starRingEnd ℂ) u * (show ℂ from P y u)).im
  /-- It is the standard one on the disc, where the pieces of the model overlap. -/
  eq_I : ∀ y, ‖centredLift y‖ < 1 → ∀ u : ℂ, P y u = (Complex.I * u : ℂ)

/-- The marked surface `X` has the complex structure of the diagram on the old piece and the
structure `P` on the torus. -/
structure IsNeckMarking (c : BoundaryCoordinates D.Surface 1)
    (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) (X : MarkedSurface (ModelSurface c)) : Prop where
  /-- The marking is holomorphic on the old piece. -/
  old : ∀ x ∈ (oldMap c).source, ∀ u : ℂ,
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ oldMap c) x (Complex.I * u : ℂ)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ oldMap c) x u)
  /-- On the torus it turns `P` into `i`. -/
  new : ∀ y ∈ (newMap c).source, ∀ u : ℂ,
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ newMap c) y (P y u)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ newMap c) y u)

/-- The data of the model have the metric of `A` outside the circle `‖ζ‖ = 2 √l` and the area
constant `K`, and `K` times their metric is at least that of the flat torus inside `‖ζ‖ = 1`. -/
structure IsNeckData (A : AnalyticData D) (K : ℝ≥0) (A' : AnalyticData (N.model hc)) : Prop where
  /-- Areas are bounded by counts. -/
  hasAreaBound : HasAreaBound A'.metric K
  /-- The metric is the old one outside. -/
  metric_old : ∀ x ∈ (oldMap c).source, oldMap c x ∉ innerSide c N.coord (2 * √l) → ∀ v w : ℂ,
    A'.metric.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v)
      (Stab.planeDeriv (oldMap c) x w) = A.metric.inner x v w
  /-- The metric is not small inside, in the coordinate of the torus. -/
  norm_le : ∀ e : OpenPartialHomeomorph AngleTorus (ModelSurface c),
    e.source = {y | l / 4 < ‖centredLift y‖} → EqOn e (newMap c) (newMap c).source →
    (∀ ζ : ℂ, l < ‖ζ‖ → ‖ζ‖ < 1 →
      e (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) = oldMap c ((N.coord.coord 0).symm ζ)) →
    ∀ y ∈ e.source, ∀ v : ℂ,
      ‖v‖ ^ 2 ≤ K * A'.metric.inner (e y) (Stab.planeDeriv e y v) (Stab.planeDeriv e y v)

/-- **A short neck**: a path over a marked surface with the structure `P` on the torus that is `i`
where a point is in the band `b < ‖ζ‖ < 1`, and a product of a path of `A` with `i` where one point
is inside the circle `‖ζ‖ = √b` and the others are outside; this path of `A` is `J` when the point
inside is in the set `U` of the torus. -/
structure IsShortNeck (A : AnalyticData D) (J : D.target.Path D.d) (U : Set AngleTorus) (K : ℝ≥0)
    (b : ℝ) (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) (X : MarkedSurface (ModelSurface c))
    (A' : AnalyticData (N.model hc)) (Q : (markedDiagram (N.model hc) X).target.Path (D.d + 1)) :
    Prop extends IsNeckMarking c P X, IsNeckData N hc A K A' where
  /-- It is a path of the data. -/
  isPath : (markedData (D := N.model hc) X A').IsPath Q
  /-- It is the complex structure where a point is in the band. -/
  eq_I : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace X.Carrier (D.d + 1),
    (∃ a ∈ points y, a ∈ X.map '' neckBand c N.coord b 1) →
      ∀ v : Fin (D.d + 1) → ℂ, Q s y v = Complex.I • v
  /-- It is a product on the split tuples. -/
  split : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ (splitChart (d := D.d)
      (neckOuter N.coord X.map.toHomeomorph (2 * √b)) (isOpen_neckInner X.map.toHomeomorph (√b / 2))
      (disjoint_neckOuter_neckInner X.map.toHomeomorph (by linarith [Real.sqrt_nonneg b]))).source,
    ∃ L : D.target.Path D.d, A.IsPath L ∧
      (p.2 ∈ X.map '' (newMap c '' U) → L s p.1 = J s p.1) ∧
      ∀ (ξ : Fin D.d → ℂ) (τ : ℂ), Q s (appendPoint (SymmetricProductSpace.map
            (neckOuter N.coord X.map.toHomeomorph (2 * √b)) p.1, p.2))
          (splitDeriv (neckOuter N.coord X.map.toHomeomorph (2 * √b))
            (isOpen_neckInner X.map.toHomeomorph (√b / 2))
            (disjoint_neckOuter_neckInner X.map.toHomeomorph (by linarith [Real.sqrt_nonneg b]))
            p (ξ, τ)) =
        splitDeriv (neckOuter N.coord X.map.toHomeomorph (2 * √b))
          (isOpen_neckInner X.map.toHomeomorph (√b / 2))
          (disjoint_neckOuter_neckInner X.map.toHomeomorph (by linarith [Real.sqrt_nonneg b]))
          p (L s p.1 ξ, Complex.I * τ)

end FurtherProofs.FloerNaturality

end
