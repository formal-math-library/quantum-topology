/-
The quantum trace of the triangle by its values on the corner arcs.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Criterion

/-!
# The quantum trace of the triangle by its values on the corner arcs

An algebra homomorphism is Lê and Yu's quantum trace of an ideal triangle exactly when the triangle
is smooth and the corner arcs go to the entries of the quantum transport matrices.

## Main results

* `FurtherNotions.SLnTriangleMap.iff_hasArcValues`: the criterion.
-/

open scoped Manifold ContDiff
open Skein

namespace FurtherNotions.SLnTriangleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  {n : ℕ} {F E' : Type*} [Fintype F] {R : Type*} [CommRing R] {o : Manifold.Orientation I D}
  {w : Rˣ} {τ : Surface.IdealTriangulation D F E'} {f : F}
  {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}

/-- **The quantum traces of a triangle are the maps of a smooth triangle with the values on the
corner arcs.** -/
theorem iff_hasArcValues :
    IsSLnTriangleMap w τ f φ ↔ τ.IsSmooth I o ∧ IsSLnTriangleMap.HasArcValues w τ f φ :=
  ⟨fun h => ⟨h.1.1, TriangleTrace.isTriangleTrace_iff.1 h.2⟩,
    fun h => ⟨⟨h.1, h.1.1⟩, TriangleTrace.isTriangleTrace_iff.2 h.2⟩⟩

end FurtherNotions.SLnTriangleMap
