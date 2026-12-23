/-
Links and their surfaces on a ground with a smaller region.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.SmallGround
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Between

/-!
# Links and surfaces on smaller grounds

The closed three-orbifold of a link on a ground stands on the ground with a smaller region, and the
maps of surfaces are the same.

## Main definition

* `FurtherProofs.Orbifold.Ground.LinkSlice.restrict`

## Main result

* `FurtherProofs.Orbifold.Ground.LinkSlice.IsMap.restrict`
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold.Ground.LinkSlice

open scoped Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y} {U : Set Y}

/-- The link with its closed three-orbifold, on the ground with a smaller region. -/
def restrict {𝒮 : Type*} [SliceType 𝒮] (K : G.LinkSlice 𝒮) (hU : IsOpen U) (hGU : G.core ⊆ U) :
    (G.restrict hU hGU).LinkSlice 𝒮 where
  link := K.link
  subset_agreeSet := (closure_mono inter_subset_left).trans K.subset_agreeSet
  slice := K.slice
  point := K.point
  isSlice := by
    obtain ⟨S, B, hB, h⟩ := K.isSlice
    exact ⟨S, B, hB.restrict hU hGU, h⟩

/-- **The maps of surfaces** do not depend on the region. -/
theorem IsMap.restrict {K K' : G.LinkSlice FloerSlice} {D : Set (ℝ × Y)} {a b : ℝ}
    {m : K.slice.homology →+ K'.slice.homology} (h : K.IsMap K' D a b m) (hU : IsOpen U)
    (hGU : G.core ⊆ U) : (K.restrict hU hGU).IsMap (K'.restrict hU hGU) D a b m := by
  obtain ⟨X, ⟨hab, E, hE, hJ, hED, hd, T, F, i, hF, h1, h2, h3⟩, hm⟩ := h
  exact ⟨X, ⟨hab, E, ⟨(prod_mono_right (closure_mono inter_subset_left)).trans hE.region, hE.early,
    hE.late⟩, hJ, hED, hd, T, F, i, hF.restrict hU hGU, h1, h2, h3⟩, hm⟩

end FurtherProofs.Orbifold.Ground.LinkSlice
