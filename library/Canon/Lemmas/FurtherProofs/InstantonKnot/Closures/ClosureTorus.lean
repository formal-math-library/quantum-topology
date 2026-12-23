/-
The surface of the closure of a knot exterior by an annulus.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.ClosureData
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusSlice
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType

/-!
# The surface of the closure by an annulus

The closure of the exterior of a knot by an annulus has a surface over the middle of the annulus,
and this surface is a torus.

## Main result

* `InstantonKnot.isOfType_surface`: the surface is a torus.
-/

open Set Topology
open GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {oM : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation oM)
  {oY : Manifold.Orientation (𝓡 3) (Closed T)}
  (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)

/-- The surface of the closure is a torus. -/
theorem isOfType_surface : Surface.IsOfType (annulusClosure hT hY).surface 1 0 0 := by
  have h := (gluing T).isOpenEmbedding_inr.isEmbedding.comp
    (isEmbedding_slice.codRestrict piece fun q => slice_subset_piece (torusCoord_two _ _ _))
  refine Surface.isOfType_torus.of_homeomorph (h.toHomeomorph.trans (Homeomorph.setCongr ?_))
  rw [surface_annulusClosure, range_comp]
  congr 1
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨q, rfl⟩
    exact torusCoord_two _ _ _
  · obtain ⟨q, hq⟩ := range_torusPoint_eq_slice.ge hy
    exact ⟨q, Subtype.ext hq⟩

end FurtherProofs.InstantonKnot
