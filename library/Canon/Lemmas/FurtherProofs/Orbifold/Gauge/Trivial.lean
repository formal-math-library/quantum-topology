/-
Functions as sections of trivial bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification

/-!
# Trivial bundles over orbifolds

The trivial bundle over a cylinder is the pull-back of that over the slice.  Identifications of
orbifolds identify trivial bundles.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.cylinder_trivial`.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.trivial`.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The trivial bundle over a cylinder. -/
theorem MetricBundle.cylinder_trivial : (trivial T V).cylinder = trivial T.cylinder V := by
  unfold cylinder trivial
  congr
  exact InstantonKnot.MetricBundle.cylinder_trivial

/-- **Trivial bundles are identified.** -/
theorem MetricFrame.IsIdentification.trivial (h : T'.IsIdentification T j) :
    (MetricBundle.trivial T' V).IsIdentification (MetricBundle.trivial T V) j := fun x hx => by
  obtain ⟨e, he⟩ := h x hx
  refine ⟨e, he, ?_, fun _ => .id ℝ V, .of_forall fun _ => contMDiffAt_const,
    .of_forall fun _ => rfl⟩
  exact InstantonKnot.MetricFrame.IsIdentification.trivial
    ⟨he.contMDiffOn.mono inter_subset_left, he.contMDiffOn_symm.mono inter_subset_left,
      fun i y hy => he.mfderiv_frame i hy.1 (.inr hy.2)⟩

end FurtherProofs.Orbifold
