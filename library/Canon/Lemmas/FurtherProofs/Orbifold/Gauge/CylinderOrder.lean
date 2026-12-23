/-
Covariant derivatives of sections over a cylinder over an orbifold which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize

/-!
# Constant paths of sections over an orbifold

A section over an orbifold is a section over the cylinder which does not depend on the time.  Its
covariant derivatives of all orders on the cylinder have the norms of those on the slice.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.orderSize_cylinder`
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Sections which do not depend on the time.** -/
theorem orderSize_cylinder (F : MetricBundle T V) (m : ℕ) {f : X → V} (hf : F.IsSmooth f)
    (p : ℝ × X) : F.cylinder.orderSize m (fun q => f q.2) p = F.orderSize m f p.2 := by
  have h : F.cylinder.IsSmooth fun q => f q.2 := InstantonKnot.MetricBundle.IsSmooth.comp_snd hf
  rw [h.orderSize_eq, hf.orderSize_eq]
  exact F.cover.orderSize_cylinder m hf _

end FurtherProofs.Orbifold.MetricBundle
