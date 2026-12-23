/-
Homeomorphisms of a surface act on its markings.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.Surface.DiscType
import Canon.Surface.GraphMarking

/-!
# Images of markings

A homeomorphism of an e-surface which preserves the orientation and fixes the boundary pointwise
carries markings to markings.

## Main result

* `FurtherTheory.Marking.exists_isImage`: the image of a marking.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar BordismPresentation

namespace FurtherTheory.Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {𝒢 : GraphFamily}

/-- **The image of a marking** under a homeomorphism which preserves the orientation and fixes the
boundary pointwise is a marking. -/
theorem exists_isImage (h : homeoGroup X.orientation (∅ : Set S)) (M : Marking X 𝒢) :
    ∃ M' : Marking X 𝒢, IsImage (h : S ≃ₜ S) M M' := by
  refine ⟨
    { curves := (fun c => (h : S ≃ₜ S) '' c) '' M.curves
      points := (h : S ≃ₜ S) '' M.points
      edges := (fun A => (h : S ≃ₜ S) '' A) '' M.edges
      distinguished := (fun A => (h : S ≃ₜ S) '' A) '' M.distinguished
      finite_curves := M.finite_curves.image _
      isSimpleClosedCurve := ?_
      pairwise_disjoint := ?_
      disjoint_boundary := ?_
      points_subset := ?_
      existsUnique_point := ?_
      distinguished_subset := image_mono M.distinguished_subset
      edge_meets := ?_
      exists_chart := ?_ }, rfl, rfl, rfl, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨γ, hγ, hr⟩ := M.isSimpleClosedCurve c hc
    exact ⟨(h : S ≃ₜ S) ∘ γ, (h : S ≃ₜ S).isEmbedding.comp hγ, by rw [range_comp, hr]⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hne
    exact (disjoint_image_iff (h : S ≃ₜ S).injective).2
      (M.pairwise_disjoint hc hc' fun e => hne (by rw [e]))
  · rintro _ ⟨c, hc, rfl⟩
    rw [← image_eq_of_subset_boundary h (Subset.rfl : I.boundary S ⊆ _)]
    exact (disjoint_image_iff (h : S ≃ₜ S).injective).2 (M.disjoint_boundary c hc)
  · rw [← image_sUnion]
    exact image_mono M.points_subset
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := M.existsUnique_point c hc
    refine ⟨(h : S ≃ₜ S) p, ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hpc⟩, ?_⟩
    rintro _ ⟨⟨q, hq, rfl⟩, hqc⟩
    exact congrArg _ (hu q ⟨hq, (h : S ≃ₜ S).injective.mem_set_image.1 hqc⟩)
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨y, hyA, hy⟩ := M.edge_meets A hA
    exact ⟨(h : S ≃ₜ S) y, mem_image_of_mem _ hyA, image_compl_cut h _ ▸ mem_image_of_mem _ hy⟩
  · intro x hx
    rw [← image_compl_cut] at hx ⊢
    obtain ⟨x, hx, rfl⟩ := hx
    refine (M.exists_chart x hx).imp ?_ ?_
    · rintro ⟨R, a, G, D, φ, hG, hφ, hxφ, he, hd⟩
      refine ⟨R, a, G, D, (h : S ≃ₜ S) ∘ φ, hG, image_points_union h M.points ▸
        isPieceChart_comp h hφ, ?_, ?_, ?_⟩
      · rw [image_comp]
        exact mem_image_of_mem _ hxφ
      · rw [image_comp, seamsIn_image, he, image_image]
        simp only [image_comp]
      · rw [image_comp, seamsIn_image, hd, image_image]
        simp only [image_comp]
    · rintro ⟨hT, he⟩
      rw [← (h : S ≃ₜ S).image_connectedComponentIn hx, seamsIn_image, he, image_empty]
      exact ⟨hT.of_homeomorph ((h : S ≃ₜ S).image _), rfl⟩

end FurtherTheory.Marking
