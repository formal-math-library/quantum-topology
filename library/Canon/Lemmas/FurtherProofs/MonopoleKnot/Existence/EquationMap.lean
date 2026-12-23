/-
The equation of monopole trajectories as a map of Banach spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation

/-!
# The equation of trajectories on sections of class `L²_2`

The trajectories of a perturbed gradient are the solutions of the perturbed Seiberg-Witten equations
on the cylinder.  Near a path which is constant for large and for small times the left side of the
equations is a map from sections of class `L²_2` to sections of class `L²_1`.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsBasePath C b`: paths between pairs of `C`, constant far out.
* `FurtherProofs.MonopoleKnot.SliceDatum.equation D p w`: the equations on the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsBoundedSection D v`: sections which are bounded with
  two derivatives.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsGaugedPath D b z J v`: the path `z` is equivalent to
  the path `b` and the section `v` of class `L²_2`.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsEquationMap D b p F`,
  `FurtherProofs.MonopoleKnot.SliceDatum.IsFixingMap D u B`: the left side of the equations near
  `b`, and the gauge fixing at `u`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The path `b` is constant for large and for small times, with values in `C`. -/
structure IsBasePath {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (C : Set (MonopoleFloer.Field Y)) (b : ℝ → MonopoleFloer.Field Y) :
    Prop where
  smooth : IsSmoothFamily b
  exists_eq_left : ∃ x ∈ C, ∀ t ≤ -1, b t = x
  exists_eq_right : ∃ x ∈ C, ∀ t ≥ 1, b t = x

namespace SliceDatum

variable (D : SliceDatum)

/-- The Seiberg-Witten equations on the cylinder, perturbed by the map `p` on the slices. -/
def equation (p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
    (w : ℝ × D.Slice → PairSpace) (x : ℝ × D.Slice) : PairSpace :=
  D.spinc.equation w x + D.pathEquiv (0, fun t => p ((D.pathEquiv.symm w).2 t)) x

/-- The section `v` is smooth, and it is bounded with its first and second derivatives. -/
structure IsBoundedSection (v : ℝ × D.Slice → PairSpace) : Prop where
  isBounded : D.spinc.pairs.IsBounded v
  isBounded_gradient : D.spinc.pairs.forms.IsBounded (D.spinc.pairs.gradient v)

/-- The path `z` is gauge equivalent to the path `b` and the section `v` of class `L²_2`, which has
the derivatives `J`. -/
structure IsGaugedPath (b z : ℝ → MonopoleFloer.Field D.Slice) (J : D.spinc.pairs.secondJets)
    (v : ℝ × D.Slice → PairSpace) : Prop where
  isSecondJet : D.spinc.pairs.IsSecondJet J.1 v
  isGaugeEquivalent : IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, z))
    (D.pathEquiv (0, b) + v)

/-- The map `F` is the left side of the equations near the path `b` with the perturbation `p`. -/
def IsEquationMap (b : ℝ → MonopoleFloer.Field D.Slice)
    (p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
    (F : D.spinc.pairs.secondJets → D.spinc.targets.jets) : Prop :=
  ∀ (J : D.spinc.pairs.secondJets) (v : ℝ × D.Slice → PairSpace),
    D.spinc.pairs.IsSecondJet J.1 v → D.spinc.targets.jetValue (F J)
      =ᵐ[D.metric.cylinder.volume] D.equation p (D.pathEquiv (0, b) + v)

/-- The operator `B` is the gauge fixing at the pair `u`. -/
def IsFixingMap (u : ℝ × D.Slice → PairSpace)
    (B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets) : Prop :=
  ∀ (J : D.spinc.pairs.secondJets) (v : ℝ × D.Slice → PairSpace),
    D.spinc.pairs.IsSecondJet J.1 v → D.spinc.targets.jetValue (B J)
      =ᵐ[D.metric.cylinder.volume] SpincBundle.fixing D.metric.cylinder u v

end SliceDatum

end FurtherProofs.MonopoleKnot
