import Canon.Lemmas.TopManifold.ProdSlice
import Mathlib.Topology.Constructions.SumProd

/-!
# A surface with a product neighbourhood

The decomposing surfaces of a sutured manifold come with a product neighbourhood, an open embedding
of `X × ℝ`. The image of `X × {0}` is a properly embedded surface, homeomorphic to `X`.

## Main statements

* `Published2.SuturedManifold.isProperSubmanifold_image_tube`: the image is properly embedded.
* `Published2.SuturedManifold.tubeHomeomorph`: the surface and its image.
-/

open Set Topology

namespace Published2.SuturedManifold

section Tube

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- A compact surface with boundary that has a product neighbourhood in a `3`-manifold is properly
embedded there. -/
theorem isProperSubmanifold_image_tube [T2Space M] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {c : X × ℝ → M} (hc : IsOpenEmbedding c) :
    TopManifold.IsProperSubmanifold 3 2 (c '' {p | p.2 = 0}) := by
  have hset : {p : X × ℝ | p.2 = 0} = univ ×ˢ {(0 : ℝ)} := by ext; simp
  have h0 : TopManifold.IsProperSubmanifold 3 2 {p : X × ℝ | p.2 = 0} := by
    rw [hset]
    exact TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
      (fun y => ⟨chartAt (EuclideanHalfSpace 2) y, mem_chart_source _ y⟩)
      ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩
  have hpre : c ⁻¹' (c '' {p | p.2 = 0}) = {p | p.2 = 0} := hc.injective.preimage_image _
  refine ⟨h0.1, IsCompact.isClosed (IsCompact.image ?_ hc.continuous), ?_⟩
  · rw [hset]
    exact isCompact_univ.prod isCompact_singleton
  · rintro _ ⟨x, hx, rfl⟩
    exact (h0.2.2 x hx).imp
      (fun h => TopManifold.HasFlatChartAt.of_isOpenEmbedding hc (by rwa [hpre]))
      (fun h => TopManifold.HasBoundaryChartAt.of_isOpenEmbedding hc (by rwa [hpre]))

/-- A space `X` and the image of its zero level under an embedding of `X × ℝ`. -/
noncomputable def tubeHomeomorph {c : X × ℝ → M} (hc : IsEmbedding c) :
    X ≃ₜ c '' {p | p.2 = 0} :=
  (hc.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans (Homeomorph.setCongr (by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl, rfl⟩
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      obtain rfl : t = 0 := ht
      exact ⟨x, rfl⟩))

theorem coe_tubeHomeomorph {c : X × ℝ → M} (hc : IsEmbedding c) (x : X) :
    (tubeHomeomorph hc x : M) = c (x, 0) := rfl

end Tube

end Published2.SuturedManifold
