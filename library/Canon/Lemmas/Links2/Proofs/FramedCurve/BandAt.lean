/-
A framed curve at one time.
-/
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Canon.Published2.FramedCurve.Band

/-!
# Bands at a time and framed curves

The two notions of a framed curve at one time agree.

## Main result

* `Published2.Links.FramedCurve.isBandAt_iff`.
-/

open scoped Manifold ContDiff

namespace Published2.Links.FramedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Bands at a time are framed curves.** A curve of tangent vectors is a band at a time exactly
when it is a framed curve at that time, for every manifold, curve and time. -/
theorem isBandAt_iff {P : ℝ → TangentBundle I M} {t : ℝ} :
    Canon.IsBandAt P t ↔ Published2.FramedCurve.IsFramedAt I P t :=
  ⟨fun h => ⟨h.smooth, h.independent⟩, fun h => ⟨h.1, h.2⟩⟩

end Published2.Links.FramedCurve
