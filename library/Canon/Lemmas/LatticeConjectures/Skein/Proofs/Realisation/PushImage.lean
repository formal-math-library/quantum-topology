/-
Images of unions and of images of graphs under embeddings.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Union
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushGraph

/-!
# Images of graphs under embeddings

An invariant is unchanged by the last stage of a family of embeddings on graphs whose points are
fixed by all stages. The image of a union is the union of the images, and the image of an image
under a left inverse is the graph itself.

## Main results

* `LatticeConjectures.Skein.IsEmbeddingFamily.map_pushGraph_of_fixed`: fixed graphs keep values.
* `LatticeConjectures.Skein.IsRegionEmbedding.pushGraph_unionGraph`,
  `LatticeConjectures.Skein.IsRegionEmbedding.pushGraph_pushGraph_of_leftInvOn`: images of unions
  and of images.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An invariant is unchanged by the last stage of a family of embeddings on a graph in its
region whose points all stages fix. -/
theorem IsEmbeddingFamily.map_pushGraph_of_fixed [CompleteSpace E] [BraidedCategory C]
    {k : Type*} [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {X : Type*} [AddCommGroup X] [Module k X]
    {U V : Set M} {Φ : ℝ → M → M} (hF : IsEmbeddingFamily o U Φ) {f : InManifold C o → X}
    (hf : IsRegionInvariant k θ V f) {T : InManifold C o} (hT : T.support ⊆ U)
    (hTV : T.support ⊆ V) (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ T.support, Φ t x = x) :
    f (Skein.pushGraph (Φ 1) T) = f T := by
  refine (hf.map_isotopic (hF.isLooseIsotopic_pushGraph hT fun t ht => ?_)).symm
  rintro _ ⟨x, hx, rfl⟩
  rw [hfix t ht x hx]
  exact hTV hx

variable {U : Set M} {Φ : M → M'}

/-- **The image of a union of graphs** is the union of their images. -/
theorem IsRegionEmbedding.pushGraph_unionGraph [T2Space M] [T2Space M']
    (hΦ : IsRegionEmbedding o o' Φ U) {T K : InManifold C o} (hT : T.support ⊆ U)
    (hK : K.support ⊆ U) (hd : Disjoint T.support K.support) :
    Skein.pushGraph (o' := o') Φ (Skein.unionGraph T K) =
      Skein.unionGraph (Skein.pushGraph Φ T) (Skein.pushGraph Φ K) := by
  have hd' : Disjoint (Skein.pushGraph (o' := o') Φ T).support
      (Skein.pushGraph (o' := o') Φ K).support := by
    rw [hΦ.support_pushGraph hT, hΦ.support_pushGraph hK]
    exact disjoint_image_image fun x hx y hy e =>
      disjoint_left.1 hd hx (hΦ.injOn (hT hx) (hK hy) e ▸ hy)
  refine InManifold.ext_figure ?_
  rw [hΦ.figure_pushGraph_eq_map (by rw [support_unionGraph hd]; exact union_subset hT hK),
    figure_unionGraph hd, figure_unionGraph hd', hΦ.figure_pushGraph_eq_map hT,
    hΦ.figure_pushGraph_eq_map hK]
  exact Prod.ext (image_union _ _ _) (image_union _ _ _)

/-- **The image under a left inverse of the image of a graph** is the graph. -/
theorem IsRegionEmbedding.pushGraph_pushGraph_of_leftInvOn (hΦ : IsRegionEmbedding o o' Φ U)
    {Ψ : M' → M} {V : Set M'} (hΨ : IsRegionEmbedding o' o Ψ V) (hV : MapsTo Φ U V)
    (hinv : LeftInvOn Ψ Φ U) {T : InManifold C o} (hT : T.support ⊆ U) :
    Skein.pushGraph (o' := o) Ψ (Skein.pushGraph (o' := o') Φ T) = T := by
  have hT' : (Skein.pushGraph (o' := o') Φ T).support ⊆ V := by
    rw [hΦ.support_pushGraph hT]
    exact (hV.mono_left hT).image_subset
  refine InManifold.ext_figure ?_
  rw [hΨ.figure_pushGraph_eq_map hT', hΦ.figure_pushGraph_eq_map hT]
  have hpt := InManifold.support_eq_figure T
  have hd : ∀ x ∈ U, ∀ v : TangentSpace I x,
      mfderiv I' I Ψ (Φ x) (mfderiv I I' Φ x v) = v := fun x hx v => by
    have he : Ψ ∘ Φ =ᶠ[𝓝 x] id := Filter.eventually_of_mem (hΦ.isOpen.mem_nhds hx) hinv
    rw [← mfderiv_comp_apply x (hΨ.mdifferentiableAt (hV hx)) (hΦ.mdifferentiableAt hx),
      he.mfderiv_eq, mfderiv_id]
    rfl
  refine Prod.ext ?_ ?_
  · change _ '' (_ '' T.figure.1) = T.figure.1
    rw [image_image]
    refine (image_congr fun z hz => ?_).trans (image_id _)
    have hz' : z.1 ∈ U := hT (hpt.symm ▸ Or.inl (mem_image_of_mem _ hz))
    exact sigma_tangent_ext (hinv hz') (Prod.ext (hd _ hz' _) (Prod.ext (hd _ hz' _) rfl))
  · change _ '' (_ '' T.figure.2) = T.figure.2
    rw [image_image]
    refine (image_congr fun w hw => ?_).trans (image_id _)
    refine Prod.ext (funext fun q => hinv (hT (hpt.symm ▸ Or.inr ?_))) rfl
    exact mem_biUnion hw (mem_range_self q)

end LatticeConjectures.Skein
