/-
Other connections of a metric bundle over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms

/-!
# Other connections of a bundle over an orbifold

Two metric connections of one bundle differ by a one-form whose values are skew maps of the fibres.
The bundle with another connection has the same gauges and the same smooth sections.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsSkewForm`: smooth one-forms with values in the skew maps
  of the fibres.
* `FurtherProofs.Orbifold.MetricBundle.twist`, `FurtherProofs.Orbifold.QuaternionBundle.twist`:
  the bundle with another connection.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.deriv_twist`: its covariant derivative.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {b : Fin n → X → V →ₗ[ℝ] V}

/-- The maps `b i x` are the components of a smooth one-form with values in the skew maps of the
fibres. -/
def IsSkewForm (F : MetricBundle T V) (b : Fin n → X → V →ₗ[ℝ] V) : Prop :=
  F.cover.IsSkewForm fun i => b i ∘ proj

/-- The bundle with the connection that differs by `b` from the given one. -/
def twist (F : MetricBundle T V) (hb : F.IsSkewForm b) : MetricBundle T V where
  cover := F.cover.twist hb
  turn_carry := F.turn_carry
  form_carry {m k y} i h hk := by
    show F.cover.form (T.carry m k) i (move m y) +
      (F.cover.turn (T.carry m k) (move m y)).toLinearEquiv.conj (b i (proj (move m y))) = _
    rw [F.form_carry i h hk, F.turn_carry h hk, proj_move m h.1]
    rfl

/-- The covariant derivative of the new connection. -/
theorem deriv_twist (hb : F.IsSkewForm b) (i : Fin n) (f : X → V) (x : X) :
    (F.twist hb).deriv i f x = F.deriv i f x + b i x (f x) := by
  have h := InstantonKnot.MetricBundle.deriv_twist hb i (f ∘ proj) (lift x)
  rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h

end MetricBundle

/-- The bundle of quaternion algebras with the connection that differs by `b` from the given
one. -/
def QuaternionBundle.twist (F : QuaternionBundle T) {b : Fin n → X → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hb : F.IsSkewForm b) (h : ∀ i x p q, b i x (p * q) = b i x p * q + p * b i x q) :
    QuaternionBundle T where
  toMetricBundle := F.toMetricBundle.twist hb
  turn_mul := F.turn_mul
  form_mul := (F.onCover.twist hb fun i x => h i (proj x)).form_mul

end FurtherProofs.Orbifold
