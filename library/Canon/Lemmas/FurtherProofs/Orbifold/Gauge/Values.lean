/-
Pairs of a section and a self-dual two-form over an orbifold of dimension four.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ValuesParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Tensor

/-!
# The values of the deformation operator over orbifolds

On an oriented Riemannian orbifold of dimension four the pairs of a section and a self-dual two-form
with values in a bundle are the sections of a bundle.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.values`: pairs of a function and a self-dual two-form.
* `FurtherProofs.Orbifold.MetricBundle.values`: pairs of a section and a self-dual two-form with
  values in a bundle.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isParallel_values_proj`,
  `FurtherProofs.Orbifold.QuaternionBundle.isParallel_selfDualPart`: the projections to both parts
  are parallel.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (valueForm)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4}

/-- Pairs of a function and a self-dual two-form. -/
def MetricFrame.values (T : MetricFrame I X 4) : MatrixBundle T 4 where
  cover := T.cover.values
  turn_carry h hk := congrArg PropertyP.valueTurn (T.turn_carry h hk)
  form_carry i h hk := congrArg valueForm (T.connection_carry h hk i)

/-- The bundle of the pairs of a section and a self-dual two-form with values in `F`. -/
def MetricBundle.values {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) : MetricBundle T (PiLp 2 fun _ : Fin 4 => V) :=
  F.tensor T.values

/-- The first component of a pair is a section of the bundle. -/
theorem MetricBundle.isParallel_values_proj {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    IsParallel F.values F (PiLp.projₗ 2 (fun _ : Fin 4 => V) 0) := F.cover.isParallel_values_proj

/-- **The projection to the self-dual part is parallel.** -/
theorem QuaternionBundle.isParallel_selfDualPart (F : QuaternionBundle T) :
    IsParallel F.values F.values (PropertyP.selfDualPart : PropertyP.FormSpace →ₗ[ℝ] _) :=
  F.onCover.isParallel_selfDualPart

end FurtherProofs.Orbifold
