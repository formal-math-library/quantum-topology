/-
The homology of a closure in terms of the closure.
-/
import Canon.InstantonFloer.Admissible.SuturedHomology
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator

/-!
# The homology of a closure

The homology of the surface of a closure is the eigenspace for the genus of the closure, and the
operator of the surface is that of the dual function.

## Main results

* `Sutured.SuturedManifold.Closure.genus_fibreSurface`: the genus of the surface is that of the
  closure.
* `InstantonFloer.Admissible.OrientationData.suturedHomology_closure`: the homology of a closure.
-/

open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [BoundarylessManifold I Y] {oY : Manifold.Orientation I Y}

omit [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] in
/-- The genus of the surface is that of the closure. -/
theorem Sutured.SuturedManifold.Closure.genus_fibreSurface (C : γ.Closure oY) :
    C.fibreSurface.genus = C.genus := by
  rw [InstantonFloer.Admissible.FibreSurface.genus, C.carrier_fibreSurface]
  rfl

namespace InstantonFloer.Admissible.OrientationData

variable {w : Set Y} {a : FloerData oY w} (d : OrientationData a)

/-- The homology of a closure. -/
theorem suturedHomology_closure {C : γ.Closure oY} (h : MeetsOddly C.fibreSurface w) :
    d.suturedHomology C.fibreSurface = topEigenspace (d.muOfMap C.dual) d.muPoint C.genus := by
  rw [d.suturedHomology_eq h, C.genus_fibreSurface]
  rfl

end InstantonFloer.Admissible.OrientationData
