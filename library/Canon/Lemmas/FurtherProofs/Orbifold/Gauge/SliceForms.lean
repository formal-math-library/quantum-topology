/-
One-forms on the slices of a cylinder over an orbifold as one-forms on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel

/-!
# One-forms on the slices of a cylinder over an orbifold

A one-form on a cylinder has a part along the slices, and a one-form on the slices is one on the
cylinder.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isParallel_tailForm`,
  `FurtherProofs.Orbifold.MetricBundle.isParallel_headForm`: both maps are parallel.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (headForm tailForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V)

theorem isParallel_tailForm : IsParallel F.cylinder.forms F.forms.cylinder (tailForm n V) :=
  F.cover.isParallel_tailForm

theorem isParallel_headForm : IsParallel F.forms.cylinder F.cylinder.forms (headForm n V) :=
  F.cover.isParallel_headForm

end FurtherProofs.Orbifold.MetricBundle
