/-
Paths of connections over an orbifold along which the linearised flow equation is onto.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed

/-!
# The linearised flow equation on smooth decaying paths

The linearised gradient flow of a perturbed Chern-Simons function along a path of connections is the
derivative in time and the perturbed Hessians.  It acts on the smooth paths of sections which decay
exponentially with all their derivatives.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsDecayingPath`: smooth decaying paths of sections.
* `FurtherProofs.Orbifold.SliceTerm.IsOntoAlong`: the linearised equation is onto.
-/

open scoped Manifold Quaternion NNReal

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The sections `u t` are a smooth path which decays exponentially with all its derivatives. -/
def MetricBundle.IsDecayingPath {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (u : ℝ → X → V) : Prop :=
  F.cylinder.IsSmooth (fun p : ℝ × X => u p.1 p.2) ∧ ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × X,
    F.cylinder.orderSize m (fun q : ℝ × X => u q.1 q.2) p ≤
      C * ENNReal.ofReal (Real.exp (-δ * |p.1|))

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T}

/-- The linearised equation along the path `A` of connections is onto on the smooth decaying
paths. -/
def SliceTerm.IsOntoAlong (S : SliceTerm F) {A : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) : Prop :=
  ∀ w : ℝ → SmoothSection F.imaginaryPairs, F.imaginaryPairs.IsDecayingPath (fun t => w t) →
    ∃ u : ℝ → SmoothSection F.imaginaryPairs, F.imaginaryPairs.IsDecayingPath (fun t => u t) ∧
      ∀ t x, HasDerivAt (fun s => u s x) (w t x - S.hessian (hA.isConnection t) (u t) x) t

end FurtherProofs.Orbifold
