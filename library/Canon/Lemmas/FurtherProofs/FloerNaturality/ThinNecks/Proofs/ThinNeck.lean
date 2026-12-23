/-
Short necks whose last circles are a circle of the torus and a thin circle over it.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks

/-!
# Short necks with a thin pair

A short neck with the lower circle of the torus for one family and the thin circle over it for the
other.  The two circles meet twice, and the region between them is so thin that it holds marked
points; near these the path is the complex structure.

## Main definitions

* `FurtherProofs.FloerNaturality.MultiPlace.thinModel`: the stabilised diagram.
* `FurtherProofs.FloerNaturality.IsThinNeck`: the paths.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FurtherTheory.FloerNaturality SymmetricProductSpace FloerAnalysis.PairBlend
open FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : MultiDiagram 3} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1} {l : ℝ}
  (hc : IsShrunkCoordinate c N.coord l) (T : MarkedCircles) {h01 : (0 : Fin 3) ≠ 1}

/-- The stabilised diagram with the first two circles of the torus. -/
abbrev MultiPlace.thinModel : PointedDiagram :=
  (N.model hc T.isTorusSystem).pair 0 1 (by decide)

/-- Its generators over those in `S`. -/
def MultiPlace.thinGenerators (S : Set (D.Generator 0 1)) : Set (N.thinModel hc T).Generator :=
  {y | ∃ x ∈ S, ∃ e, y.1 = gluePoint (oldMap c) (x.1, newMap c e)}

/-- Data with the same metric have the same metric over marked surfaces. -/
theorem inner_markedData_thin {N : MultiPlace D} {hc : IsShrunkCoordinate c N.coord l}
    {T : MarkedCircles} {B : AnalyticData ((N.pair h01).model hc)}
    {A' : AnalyticData (N.thinModel hc T)} {Y : MarkedSurface (ModelSurface c)}
    (hm : A'.metric = B.metric) (y : Y.Carrier) (v w : ℂ) :
    (markedData (D := N.thinModel hc T) Y A').metric.inner y (Complex.I * v) w =
      (markedData (D := (N.pair h01).model hc) Y B).metric.inner y (Complex.I * v) w := by
  obtain ⟨q, rfl⟩ := Y.map.surjective y
  have hs := (Y.map.mfderivToContinuousLinearEquiv (by simp) q).surjective
  obtain ⟨v, rfl⟩ := hs v
  obtain ⟨w, rfl⟩ := hs w
  refine (metric_markedData (D := N.thinModel hc T) Y A' q v w).trans (Eq.trans ?_
    (metric_markedData (D := (N.pair h01).model hc) Y B q v w).symm)
  rw [hm]
  rfl

/-- **A thin neck**: a short neck for the coordinate circles whose path is also one of the data `A'`
of the diagram with the circles `T`, which have the same metric.  On the split tuples it is a
product of `J` with `i` also where `J` is the complex structure. -/
structure IsThinNeck (A : AnalyticData (D.pair 0 1 h01)) (J : D.PathOn) (U : Set AngleTorus)
    (K : ℝ≥0) (b : ℝ) (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus)
    (X : MarkedSurface (ModelSurface c)) (B : AnalyticData ((N.pair h01).model hc))
    (A' : AnalyticData (N.thinModel hc T))
    (Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace X.Carrier (D.d + 1))) :
    Prop extends IsShortNeck (N.pair h01) hc A J U K b P X B Q where
  /-- The metrics are equal. -/
  metric_eq : A'.metric = B.metric
  /-- It is a path of the data with the circles `T`. -/
  isPath_thin : (markedData (D := N.thinModel hc T) X A').IsPath Q
  /-- It is a product of `J` where `J` is the complex structure. -/
  split_of_eq_I : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ (splitChart (d := D.d)
      (neckOuter N.coord X.map.toHomeomorph (2 * √b)) (isOpen_neckInner X.map.toHomeomorph (√b / 2))
      (disjoint_neckOuter_neckInner X.map.toHomeomorph (by linarith [Real.sqrt_nonneg b]))).source,
    (∀ v : Fin D.d → ℂ, J s p.1 v = Complex.I • v) →
      ∀ (ξ : Fin D.d → ℂ) (τ : ℂ), Q s (appendPoint (SymmetricProductSpace.map
            (neckOuter N.coord X.map.toHomeomorph (2 * √b)) p.1, p.2))
          (splitDeriv (neckOuter N.coord X.map.toHomeomorph (2 * √b))
            (isOpen_neckInner X.map.toHomeomorph (√b / 2))
            (disjoint_neckOuter_neckInner X.map.toHomeomorph (by linarith [Real.sqrt_nonneg b]))
            p (ξ, τ)) =
        splitDeriv (neckOuter N.coord X.map.toHomeomorph (2 * √b))
          (isOpen_neckInner X.map.toHomeomorph (√b / 2))
          (disjoint_neckOuter_neckInner X.map.toHomeomorph (by linarith [Real.sqrt_nonneg b]))
          p (J s p.1 ξ, Complex.I * τ)

end FurtherProofs.FloerNaturality

end
