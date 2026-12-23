/-
The forms which give the operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.DualForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceForm

/-!
# Forms of the operators

The differential of instanton homology counts the trajectories of dimension one up to translations.
The operators of surfaces and of a point are integrals of forms over those of dimension two and
four.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceDatum.surfaceForm N f`: the form of the surface dual to `f`.
* `FurtherProofs.InstantonKnot.SliceDatum.pointForm N`: the form of a point.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}

/-- The form on the connections over a slice which belongs to the surface dual to `f`. -/
def SliceDatum.surfaceForm (N : SliceDatum J) (f : N.Slice → ℂ) :
    SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) 2 :=
  N.bundle.surfaceForm fun y => dualForm (N.frame.formComponents (Manifold.angularForm J f) y)

/-- The form on the connections over a slice which belongs to a point, in the mean over the
points. -/
def SliceDatum.pointForm [J.Boundaryless] (N : SliceDatum J) :
    SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) 4 :=
  (N.frame.volume.real univ)⁻¹ • N.bundle.pointClassForm

end FurtherProofs.InstantonKnot
