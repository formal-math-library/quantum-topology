/-
Laws for the images of ribbon graphs under embeddings.
-/
import Canon.Lemmas.Links2.GraphsIn.Map
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Skein.Module.RibbonCoefficients

/-!
# Laws for images of ribbon graphs

## Main results

* `Published2.GraphsIn.eq_map_iff_carries`, `Published2.GraphsIn.eq_map_iff_isImage`: the image is
  the graph onto which the map carries the given one.
* `Published2.GraphsIn.map_map`, `Published2.GraphsIn.map_congr`: composites, and maps that agree
  near the graph.
-/

namespace Published2.GraphsIn

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The image of a ribbon graph is the one graph onto which the map carries it. -/
theorem eq_map_iff_carries (T : InManifold C o) {f : M → M'} (h : EmbedsNear o o' f T.support)
    (T' : InManifold C o') : T' = map T f h ↔ T.Carries f T' := by
  constructor
  · rintro rfl
    exact InManifold.carries_iff.2 ⟨rfl, rfl⟩
  · exact fun hc => InManifold.ext_figure (Prod.ext hc.1 (InManifold.carries_iff.1 hc).2)

/-- The image of a ribbon graph is the one graph that is its image as a coloured ribbon graph. -/
theorem eq_map_iff_isImage (T : InManifold C o) {f : M → M'} (h : EmbedsNear o o' f T.support)
    (T' : InManifold C o') :
    T' = map T f h ↔ InManifold.IsImage (C := C) (o := o) (o' := o') f T T' := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · exact fun hc => InManifold.ext_figure (Prod.ext hc.1 hc.2)

/-- The image of a ribbon graph depends only on the map near the graph. -/
theorem map_congr {T : InManifold C o} {f f' : M → M'} (h : EmbedsNear o o' f T.support)
    (h' : EmbedsNear o o' f' T.support) (he : ∀ p ∈ T.support, f =ᶠ[𝓝 p] f') :
    map T f h = map T f' h' := by
  refine InManifold.ext_figure (Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_))
  · have hz' := he z.1 (InManifold.fst_mem_support_of_mem_strands T hz)
    exact sigma_tangent_ext hz'.self_of_nhds
      (Prod.ext (by rw [hz'.mfderiv_eq]; rfl) (Prod.ext (by rw [hz'.mfderiv_eq]; rfl) rfl))
  · exact Prod.ext (funext fun q => (he _ (InManifold.range_subset_support_of_mem_coupons T hw
      (mem_range_self q))).self_of_nhds) rfl

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
  [ChartedSpace H'' M''] [IsManifold I'' ∞ M''] {o'' : Manifold.Orientation I'' M''}

/-- The image of an image is the image under the composite. -/
theorem map_map {T : InManifold C o} {f : M → M'} {g : M' → M''} (hf : EmbedsNear o o' f T.support)
    (hg : EmbedsNear o' o'' g (map T f hf).support) (hgf : EmbedsNear o o'' (g ∘ f) T.support) :
    map (map T f hf) g hg = map T (g ∘ f) hgf := by
  refine InManifold.ext (image_image _ _ _) ?_ (image_image _ _ _)
  refine (image_image _ _ _).trans (image_congr fun z hz => ?_)
  have hz' := InManifold.fst_mem_support_of_mem_strands T hz
  rw [mfderiv_comp z.1 (hg.mdifferentiableAt ((support_map T hf).symm ▸ mem_image_of_mem f hz'))
    (hf.mdifferentiableAt hz')]
  rfl

end Published2.GraphsIn
