/-
The two-form of a unit vector field of a bifold on the cylinder over it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DualForms

/-!
# The two-form of a unit vector field

The signs of trajectories over a closed bifold use a unit vector field.  The dual of its one-form is
an orienting two-form on the cylinder over the bifold, which does not contain the time.

## Main definition

* `FurtherProofs.Orbifold.Official.fieldDual`: the two-form.

## Main result

* `FurtherProofs.Orbifold.Official.isOrientingForm_fieldDual`
-/

open scoped Manifold
open InstantonWeb
open FarTopology.Excision (OrbifoldField)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] {K : Set M}
  {A : BifoldAtlas 3 I M K} {g : BifoldMetric A} (hA : ∀ i, Convex ℝ (A.domain i))
  (ξ : OrbifoldField g)

/-- The two-form of the field `ξ` on the cylinder over the bifold, up to the sign of the one-form
which is used for orientations. -/
def fieldDual (p : ℝ × Bifold A) : Matrix (Fin 4) (Fin 4) ℝ :=
  dualForm fun j => -fieldValue hA ξ p.2 j

/-- **The two-form of the field** is smooth, and it has no zeros. -/
theorem isOrientingForm_fieldDual (ho : A.IsOriented) :
    (metricFrame g ho hA).cylinder.IsOrientingForm (fieldDual hA ξ) :=
  isOrientingForm_dualForm (isSmooth_fieldValue ho hA ξ).neg fun p h => by
    have h1 (j : Fin 3) : fieldValue hA ξ p j = 0 :=
      neg_eq_zero.1 (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℝ => v j) h)
    simpa [h1] using sum_fieldValue_sq hA ξ p

end FurtherProofs.Orbifold.Official
