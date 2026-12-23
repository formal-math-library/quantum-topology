import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.KnotStep
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.OfKnotSteps

/-!
# Integral degrees

Integral homology spheres are joined to the three-sphere by integral surgeries on knots between
such, along each of which integral degrees pass.  So the absolute degree of every generator of a
diagram of an integral homology sphere is an integer.

## Main results

* `FurtherProofs.InvolutiveCobordism.hasIntegralDegrees_of_isIntegralHomologySphere`: the
  degrees are integers.
-/

open scoped Manifold ContDiff
open FloerAnalysis

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **The absolute degrees over an integral homology sphere are integers.** -/
theorem hasIntegralDegrees_of_isIntegralHomologySphere {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) (h : Manifold3.IsIntegralHomologySphere (𝓡 3) Y)
    (o : Manifold.Orientation (𝓡 3) Y) : HasIntegralDegrees deg o :=
  hasIntegralDegrees_of_knot_steps hdeg
    (fun _ _ hM hN _ _ _ hs => hasIntegralDegrees_iff_of_surgery hdeg hM hN hs) h o

end FurtherProofs.InvolutiveCobordism

end
