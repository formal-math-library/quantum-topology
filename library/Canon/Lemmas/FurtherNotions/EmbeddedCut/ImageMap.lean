import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Ends
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.EmbeddingImage

/-!
# The image map is open

The topology of a set of submanifolds is the finest one for which the images of the embeddings of
each compact manifold vary continuously. A submanifold near the image of an embedding is the image
of an embedding near it.

## Main results

* `FurtherNotions.EmbeddedCut.eventually_exists_range_eq`
-/

open Set Function Topology Filter Manifold ComparisonTheorems.CobordismCategory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.EmbeddedCut

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type v} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {S : Set (Set E)}

/-- A submanifold near the image of an embedding is the image of an embedding near it. -/
theorem eventually_exists_range_eq {f₀ : Emb E I M} (h₀ : range f₀.1 ∈ S) {p : Emb E I M → Prop}
    (hp : ∀ᶠ f in 𝓝 f₀, p f) :
    ∀ᶠ N : S in @nhds S (imageTopology E I S) ⟨range f₀.1, h₀⟩, ∃ f, p f ∧ range f.1 = N := by
  let _ := imageTopology E I S
  obtain ⟨U, hUp, hU, hf₀⟩ := eventually_nhds_iff.1 hp
  refine eventually_nhds_iff.2 ⟨{N | ∃ f ∈ U, range f.1 = N},
    fun N ⟨f, hf, hN⟩ => ⟨f, hUp f hf, hN⟩, (isOpen_imageTopology_iff E I).2
      fun M' _ _ _ _ => isOpen_iff_mem_nhds.2 ?_, f₀, hf₀, rfl⟩
  rintro ⟨f', hf'⟩ ⟨f, hf, hff'⟩
  obtain ⟨φ, hφ⟩ := f.2.exists_diffeomorph_of_range_eq f'.2 hff'
  let r : {f : Emb E I M' // range f.1 ∈ S} → Emb E I M := fun g =>
    ⟨⟨g.1.1 ∘ φ, g.1.1.contMDiff.comp φ.contMDiff⟩, g.1.2.comp_diffeomorph φ⟩
  have hr : Continuous r := continuous_emb_comp continuous_subtype_val φ.contMDiff fun _ _ => rfl
  have hr' : r ⟨f', hf'⟩ ∈ U := by
    rwa [show r ⟨f', hf'⟩ = f from Subtype.ext (ContMDiffMap.ext hφ)]
  filter_upwards [hr.continuousAt.preimage_mem_nhds (hU.mem_nhds hr')] with g hg
  exact ⟨r g, hg, φ.surjective.range_comp g.1.1⟩

end FurtherNotions.EmbeddedCut
