/-
Smooth families of trajectories.
-/
import Canon.InstantonFloer.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DecayingFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Basic

/-!
# Smooth families of trajectories

The trajectories of the perturbed Chern-Simons function which start at one connection and end at
transforms of another one form families, smooth in the parameter, the time and the point together.
The derivatives of such a family are solutions of the linearised equation, up to covariant
derivatives.  In other gauges the connections of a family differ by forms which decay at both ends.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceTerm.IsRegularAt S A k`: the linearised equation at `A` is
  onto, and its solutions have the dimension `k`.
* `FurtherProofs.InstantonKnot.SliceTerm.IsVariation S A b`: the decaying solutions `b` of the
  linearised equation.
* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectoryChart S X Y V φ`: the families.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)

/-- The linearised equation at the connection `A` over the cylinder is onto, and its solutions have
the dimension `k`. -/
def IsRegularAt (A : ℝ × N → FormSpace) (k : ℕ) : Prop :=
  ∀ (hA : F.cylinder.IsConnection A) (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) (C : ℝ≥0)
    (hC : F.cylinder.imaginaryForms.IsEmbedded C), (S.line.sliceDeriv hA hb hC 0).IsFredholm ∧
      Function.Surjective (S.line.sliceDeriv hA hb hC 0) ∧
        finrank ℝ (S.line.sliceDeriv hA hb hC 0).ker = k

/-- The form `b` solves the linearised equation with gauge fixing at the connection `A` over the
cylinder, and decays exponentially with all its derivatives. -/
structure IsVariation (A b : ℝ × N → FormSpace) : Prop where
  isConnection : F.cylinder.IsConnection b
  equation (p : ℝ × N) : F.cylinder.deformation A b p + S.line.deriv A b p = 0
  exists_orderSize_le : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p, F.cylinder.forms.orderSize m b p ≤
    C * ENNReal.ofReal (Real.exp (-δ * |p.1|))

/-- **Smooth families of trajectories** from `X` to transforms of `Y`, with parameters in `V`. -/
structure IsTrajectoryChart (X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) {k : ℕ}
    (V : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop where
  isOpen : IsOpen V
  injOn : InjOn φ V
  isSmoothFamily : F.forms.cylinder.IsSmoothFamily V fun s p => φ s p.1 p.2
  exists_isTrajectory {s} : s ∈ V →
    ∃ g ∈ F.gaugeGroup, S.IsTrajectory X (F.gaugeTransform g Y) (φ s)
  isRegularAt {s} : s ∈ V → S.IsRegularAt (pathForm (φ s)) k
  exists_isVariation {s} : s ∈ V → ∃ v : Fin k → ℝ × N → FormSpace, LinearIndependent ℝ v ∧
    ∀ j, S.IsVariation (pathForm (φ s)) (v j) ∧ ∃ ξ : ℝ × N → ℍ[ℝ], F.cylinder.IsSmooth ξ ∧
      (∀ p, (ξ p).re = 0) ∧ ∀ p, v j p = F.cylinder.covForm (pathForm (φ s)) ξ p +
        headForm 3 ℍ[ℝ] (fderiv ℝ (fun s => φ s p.1 p.2) s (EuclideanSpace.single j 1))
  exists_isDecayingFamily : ∃ (A : ℝ × N → FormSpace)
    (w : EuclideanSpace ℝ (Fin k) → ℝ × N → FormSpace)
    (u : EuclideanSpace ℝ (Fin k) → ℝ × N → ℍ[ℝ]), (F.prod F.forms).IsDecayingFamily V
        (fun s p => (consForm 3 ℍ[ℝ]).symm (w s p)) ∧ F.cylinder.IsSmoothFamily V u ∧
      ∀ s ∈ V, u s ∈ F.cylinder.gaugeGroup ∧
        F.cylinder.gaugeTransform (u s) (A + w s) = pathForm (φ s)

end FurtherProofs.InstantonKnot.SliceTerm
