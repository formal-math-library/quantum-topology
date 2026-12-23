/-
The quantum trace of ideal triangles in terms of its values on arcs.
-/
import Canon.QuantumTrace.SLn.Trace.Triangle

/-!
# The quantum trace of ideal triangles and the arcs around the corners

The quantum trace of ideal triangles is the one homomorphism on the stated `SLₙ` skein algebra that
sends the arcs around the corners to the entries of the quantum transport matrices.

## Main results

* `FurtherTheorems.SLnQuantumTrace.forall_hasArcValues_iff`: the values on the arcs suffice.
-/

open scoped Manifold ContDiff
open Function Surface Skein

namespace FurtherTheorems.SLnQuantumTrace

/-- A homomorphism on the stated skein algebra of ideal triangles has the values of the quantum
transport matrices on the arcs around the corners just when it is the quantum trace. -/
theorem forall_hasArcValues_iff {D : Type*} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) D} {n : ℕ} {F E : Type*} [Fintype F] {R : Type*} [CommRing R]
    {τ : IdealTriangulation D F E} (hn : 2 ≤ n) {w : Rˣ} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n} :
    (∀ f, IsSLnTriangleMap.HasArcValues w τ f φ) ↔
      ∀ x, φ x = triangleTrace hn w hτ hinj (.ofStated n o R (w ^ n) x) := by
  have h := hasArcValues_of_frame hn hτ hinj (existsUnique_triangleTrace hn w hτ hinj).choose_spec.1
  refine ⟨fun hφ => DFunLike.congr_fun (FurtherTheory.CornerGeneration.eq_of_isSLnTriangleMap hn hτ
    hinj (fun f => FurtherNotions.SLnTriangleMap.iff_hasArcValues.2 ⟨hτ, hφ f⟩)
    fun f => FurtherNotions.SLnTriangleMap.iff_hasArcValues.2 ⟨hτ, h f⟩), fun hφ f => ?_⟩
  convert h f
  exact AlgHom.ext hφ

end FurtherTheorems.SLnQuantumTrace
