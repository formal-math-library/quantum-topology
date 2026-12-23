/-
Framed arcs in a manifold.
-/
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.FramedCurve
import Canon.Published2.FramedCurve.Band

/-!
# Regular bands and framed curves

The two notions of a framed curve on a set of times agree.

## Main result

* `Published2.Links.FramedCurve.isRegularBand_iff`.
-/

open scoped Manifold ContDiff

namespace Published2.Links.FramedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Regular bands are framed curves.** A curve of tangent vectors is a regular band on a set of
times exactly when it is a framed curve there. -/
theorem isRegularBand_iff {γ : ℝ → TangentBundle I M} {D : Set ℝ} :
    Canon.Skein.IsRegularBand γ D ↔ Published2.FramedCurve.IsFramedOn I γ D :=
  ⟨fun h => ⟨h.smooth, h.independent⟩, fun h => ⟨h.1, h.2⟩⟩

end Published2.Links.FramedCurve
