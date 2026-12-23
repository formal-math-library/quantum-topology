/-
Smooth parametrisations of spaces of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Variation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test

/-!
# Smooth parametrisations of spaces of solutions

## Main definitions

* `FurtherProofs.Orbifold.Problem.IsSmoothChart V γ`: smooth parametrisations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (IsOrbitChart)

open FurtherProofs.InstantonKnot (variation)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {k : ℕ}

namespace Problem

open FurtherProofs.InstantonKnot (IsOrbitChart)

open FurtherProofs.InstantonKnot (variation)

variable {P : Problem F.theory Λ Φ} {K : Set (Λ × (M → FormSpace))}

/-- The derivative of a family of solutions. -/
def derivative (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K) (s : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Λ × (M → FormSpace) :=
  (fderiv ℝ (fun u => (γ u).parameter) s).toLinearMap.prod
    (InstantonKnot.variation (fun u => (γ u).field) s)

/-- The derivatives in `s` of the coordinates at the solution `γ s`. -/
def transition (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K) (s : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  fderiv ℝ (fun u => coordinates k (γ s) (γ u)) s

variable [T2Space M] [P.IsInvariant K]

/-- **Smooth parametrisations** of the solutions in `K` up to gauge equivalence.  The derivatives
are tangent vectors up to covariant derivatives. -/
structure IsSmoothChart (V : Set (EuclideanSpace ℝ (Fin k)))
    (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K) : Prop extends
    IsOrbitChart F.boundedGaugeGroup edist (coordinates k) V γ where
  isSmoothFamily : F.forms.IsSmoothFamily V fun s => (γ s).field
  contDiffOn_parameter : ContDiffOn ℝ ∞ (fun s => (γ s).parameter) V
  exists_gaugePart : ∀ s ∈ V, ∀ v, ∃ ξ : M → ℍ[ℝ], F.IsSmooth ξ ∧ (∀ x, (ξ x).re = 0) ∧
    derivative γ s v = ∑ i, transition γ s v i •
      direction (P.frameAt ((γ s).parameter, (γ s).field) k i) + (0, F.covForm (γ s).field ξ)

end Problem

end FurtherProofs.Orbifold
