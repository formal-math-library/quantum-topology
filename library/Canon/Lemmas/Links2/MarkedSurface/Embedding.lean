/-
Curve diagrams under an embedding of marked surfaces.
-/
import Canon.Lemmas.MarkedSurface.Moves.Crosscut
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.MarkedSurface.Lamination

/-!
# Curve diagrams under an embedding of marked surfaces

Let `h` be an embedding of the surface `S` in the surface `T` under which the marked points `M` of
`S` are the points that go to the marked points `N` of `T`.  By invariance of domain `h` maps the
domain of a planar chart onto an open set, so the chart is carried to `T`.  Hence `h` carries curve
diagrams on `S`, and the pictures that the relations of the skein algebra speak of, to such on `T`.

## Main definitions

* `Published2.MarkedSurface.IsMarkedEmbedding`: the embeddings of marked surfaces.

## Main results

* `Published2.MarkedSurface.exists_chart_image`: the chart carried to `T`.
* `Published2.MarkedSurface.isOpen_image_source`: invariance of domain.
* `Published2.MarkedSurface.isCurveDiagram_image`, `Published2.MarkedSurface.isResolution_image`,
  `Published2.MarkedSurface.isLoopRemoval_image`, `Published2.MarkedSurface.hasMonogon_image`,
  `Published2.MarkedSurface.transverse_image`: images of diagrams and of the pictures in the
  relations.
-/

open Set Topology Filter
open scoped Manifold ContDiff

namespace Published2.MarkedSurface

open _root_.MarkedSurface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {h : S → T}

/-! ### Charts -/

/-- The image of an open set under an embedding is open if it consists of inner points of the image
of the embedding. -/
theorem isOpen_image_of_subset_interior (hh : IsEmbedding h) {V : Set S} (hV : IsOpen V)
    (hVh : h '' V ⊆ interior (range h)) : IsOpen (h '' V) := by
  obtain ⟨W, hW, rfl⟩ := hh.isInducing.isOpen_iff.1 hV
  have : h '' (h ⁻¹' W) = W ∩ interior (range h) := by
    refine Subset.antisymm (fun y hy => ⟨?_, hVh hy⟩) fun y hy => ?_
    · obtain ⟨x, hx, rfl⟩ := hy
      exact hx
    · obtain ⟨x, rfl⟩ := interior_subset hy.2
      exact ⟨x, hy.1, rfl⟩
  rw [this]
  exact hW.inter isOpen_interior

/-- A chart of `S` whose domain has an open image, carried to `T` by the embedding. -/
theorem exists_chart_image {X : Type*} [TopologicalSpace X] (hh : IsEmbedding h)
    (e : OpenPartialHomeomorph S X) (he : e.source.Nonempty) (ho : IsOpen (h '' e.source)) :
    ∃ e' : OpenPartialHomeomorph T X, e'.source = h '' e.source ∧ e'.target = e.target ∧
      ∀ x ∈ e.source, e' (h x) = e x := by
  obtain ⟨x₀, -⟩ := he
  have : Nonempty S := ⟨x₀⟩
  let k := Function.invFunOn h e.source
  have hk {x : S} (hx : x ∈ e.source) : k (h x) = x :=
    hh.injective.injOn.leftInvOn_invFunOn hx
  have hkc : ContinuousOn k (h '' e.source) :=
    hh.isInducing.continuousOn_iff.2 (continuousOn_id.congr fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact congrArg h (hk hx))
  refine ⟨{ toFun := e ∘ k
            invFun := h ∘ e.symm
            source := h '' e.source
            target := e.target
            map_source' := ?_
            map_target' := fun z hz => mem_image_of_mem h (e.map_target hz)
            left_inv' := ?_
            right_inv' := fun z hz => ?_
            open_source := ho
            open_target := e.open_target
            continuousOn_toFun := ?_
            continuousOn_invFun := hh.continuous.comp_continuousOn e.continuousOn_symm },
    rfl, rfl, fun x hx => congrArg e (hk hx)⟩
  · rintro _ ⟨x, hx, rfl⟩
    change e (k (h x)) ∈ e.target
    rw [hk hx]
    exact e.map_source hx
  · rintro _ ⟨x, hx, rfl⟩
    exact congrArg h ((congrArg (e.symm ∘ e) (hk hx)).trans (e.left_inv hx))
  · exact (congrArg e (hk (e.map_target hz))).trans (e.right_inv hz)
  · refine e.continuousOn.comp hkc ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hk hx).symm ▸ hx

/-- **Invariance of domain.**  An embedding in a surface maps the domain of a planar chart onto an
open set. -/
theorem isOpen_image_source {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [ChartedSpace G T]
    (hF : Module.finrank ℝ F = 2) (hh : IsEmbedding h) (e : OpenPartialHomeomorph S ℂ) :
    IsOpen (h '' e.source) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  let c := chartAt G (h x)
  have hU : IsOpen (e.source ∩ h ⁻¹' c.source) :=
    e.open_source.inter (c.open_source.preimage hh.continuous)
  have hUe : e.source ∩ h ⁻¹' c.source ⊆ e.source := inter_subset_left
  have hV : IsOpen (e '' (e.source ∩ h ⁻¹' c.source)) := e.isOpen_image_of_subset_source hU hUe
  let φ : ℂ → F := fun z => J (c (h (e.symm z)))
  have hφ {u : S} (hu : u ∈ e.source) : φ (e u) = J (c (h u)) :=
    congrArg (fun v => J (c (h v))) (e.left_inv hu)
  have hφc : ContinuousOn φ (e '' (e.source ∩ h ⁻¹' c.source)) := by
    refine J.continuous.comp_continuousOn (c.continuousOn.comp
      (hh.continuous.comp_continuousOn (e.continuousOn_symm.mono ?_)) ?_)
    · rintro _ ⟨u, hu, rfl⟩
      exact e.map_source hu.1
    · rintro _ ⟨u, hu, rfl⟩
      change h (e.symm (e u)) ∈ c.source
      rw [e.left_inv hu.1]
      exact hu.2
  have hφi : InjOn φ (e '' (e.source ∩ h ⁻¹' c.source)) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    rw [hφ hu.1, hφ hv.1] at huv
    exact congrArg e (hh.injective (c.injOn hu.2 hv.2 (J.injective huv)))
  have hW := isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
    Complex.finrank_real_complex hF hV hφc hφi
  refine mem_of_superset ((c.isOpen_inter_preimage (hW.preimage J.continuous)).mem_nhds
    ⟨mem_chart_source G _, e x, ⟨x, ⟨hx, mem_chart_source G _⟩, rfl⟩, hφ hx⟩) ?_
  rintro y ⟨hy, _, ⟨u, hu, rfl⟩, huy⟩
  rw [hφ hu.1] at huy
  exact ⟨u, hu.1, c.injOn hu.2 hy (J.injective huy)⟩

/-! ### Diagrams -/

/-- The map `h` is an embedding of the marked surface `(S, M)` in the marked surface `(T, N)`. -/
structure IsMarkedEmbedding (M : Set S) (N : Set T) (h : S → T) : Prop where
  /-- The map is an embedding. -/
  isEmbedding : IsEmbedding h
  /-- The marked points of `S` are the points that go to marked points of `T`. -/
  preimage_eq : h ⁻¹' N = M
  /-- The image covers a neighbourhood of the images of the marked points. -/
  image_subset_interior : h '' M ⊆ interior (range h)

variable {M : Set S} {N : Set T}

/-- The marked points of the image. -/
theorem IsMarkedEmbedding.mem_iff (hh : IsMarkedEmbedding M N h) {x : S} : h x ∈ N ↔ x ∈ M := by
  rw [← hh.preimage_eq]
  rfl

/-- A composite of embeddings of marked surfaces is one. -/
theorem IsMarkedEmbedding.comp {U : Type*} [TopologicalSpace U] {P : Set U} {k : T → U}
    (hk : IsMarkedEmbedding N P k) (hh : IsMarkedEmbedding M N h) :
    IsMarkedEmbedding M P (k ∘ h) where
  isEmbedding := hk.isEmbedding.comp hh.isEmbedding
  preimage_eq := by rw [preimage_comp, hk.preimage_eq, hh.preimage_eq]
  image_subset_interior := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_interior.2 ⟨k '' (k ⁻¹' interior (range k) ∩ interior (range h)), ?_,
      isOpen_image_of_subset_interior hk.isEmbedding
        ((isOpen_interior.preimage hk.isEmbedding.continuous).inter isOpen_interior) ?_,
      h x, ⟨?_, hh.image_subset_interior ⟨x, hx, rfl⟩⟩, rfl⟩
    · rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
      obtain ⟨x, rfl⟩ := interior_subset hy
      exact ⟨x, rfl⟩
    · rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
      exact hy
    · exact hk.image_subset_interior ⟨h x, hh.mem_iff.2 hx, rfl⟩

/-- The picture of an image in the chart of the image. -/
theorem image_inter_source_of_image {X : Type*} [TopologicalSpace X] (hi : Function.Injective h)
    {e : OpenPartialHomeomorph S X} {e' : OpenPartialHomeomorph T X}
    (hs : e'.source = h '' e.source) (he : ∀ x ∈ e.source, e' (h x) = e x) (K : Set S) :
    e' '' (h '' K ∩ e'.source) = e '' (K ∩ e.source) := by
  rw [hs, ← image_inter hi, image_image]
  exact image_congr fun x hx => he x hx.2

/-- The image of a planar picture is planar. -/
theorem planarAt_image (hh : IsEmbedding h)
    (hpl : ∀ e : OpenPartialHomeomorph S ℂ, IsOpen (h '' e.source)) {K : Set S} {p : S} {A : Set ℂ}
    (hK : PlanarAt K p A) : PlanarAt (h '' K) (h p) A := by
  obtain ⟨e, hp, hp0, he⟩ := hK
  obtain ⟨e', hs, ht, he'⟩ := exists_chart_image hh e ⟨p, hp⟩ (hpl e)
  exact ⟨e', hs ▸ mem_image_of_mem h hp, (he' p hp).trans hp0, by
    rw [image_inter_source_of_image hh.injective hs he', ht, he]⟩

/-- The image of a half-planar picture at an inner point of the image is half-planar. -/
theorem halfPlanarAt_image (hh : IsEmbedding h) {K : Set S} {p : S} {A : Set ℂ}
    (hK : HalfPlanarAt K p A) (hp : h p ∈ interior (range h)) : HalfPlanarAt (h '' K) (h p) A := by
  obtain ⟨e₀, hp₀, hp0, he₀⟩ := hK
  let e := e₀.restrOpen (h ⁻¹' interior (range h)) (isOpen_interior.preimage hh.continuous)
  have he : e '' (K ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' A ∩ e.target := by
    rw [image_inter_source_eq_iff] at he₀ ⊢
    exact fun x hx => he₀ x hx.1
  obtain ⟨e', hs, ht, he'⟩ := exists_chart_image hh e ⟨p, hp₀, hp⟩
    (isOpen_image_of_subset_interior hh e.open_source (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2))
  exact ⟨e', hs ▸ mem_image_of_mem h ⟨hp₀, hp⟩, (congrArg Subtype.val (he' p ⟨hp₀, hp⟩)).trans hp0,
    by rw [image_inter_source_of_image hh.injective hs he', ht, he]⟩

section

variable (hh : IsMarkedEmbedding M N h)
  (hpl : ∀ e : OpenPartialHomeomorph S ℂ, IsOpen (h '' e.source))
include hh

include hpl in
/-- The image of a curve diagram is a curve diagram. -/
theorem isCurveDiagram_image {K : Set S} (hK : IsCurveDiagram M K) : IsCurveDiagram N (h '' K) where
  isCompact := hK.isCompact.image hh.isEmbedding.continuous
  unmarked := by
    rintro _ ⟨p, hp, rfl⟩ hpN
    exact (hK.unmarked p hp fun hpM => hpN (hh.mem_iff.2 hpM)).imp
      (planarAt_image hh.isEmbedding hpl) (planarAt_image hh.isEmbedding hpl)
  marked := by
    rintro _ ⟨p, hp, rfl⟩ hpN
    have hpM := hh.mem_iff.1 hpN
    obtain ⟨dirs, hne, hd, h'⟩ := hK.marked p hp hpM
    exact ⟨dirs, hne, hd, h'.imp (planarAt_image hh.isEmbedding hpl)
      (And.imp_right fun h' => halfPlanarAt_image hh.isEmbedding h'
        (hh.image_subset_interior ⟨p, hpM, rfl⟩))⟩
  finite_marked := by
    refine (hK.finite_marked.image h).subset ?_
    rintro _ ⟨⟨p, hp, rfl⟩, hpN⟩
    exact ⟨p, ⟨hp, hh.mem_iff.1 hpN⟩, rfl⟩

include hpl in
/-- The images of the two resolutions of a crossing are the two resolutions of its image. -/
theorem isResolution_image {K K₁ K₂ : Set S} {p : S} (hK : IsResolution M K p K₁ K₂) :
    IsResolution N (h '' K) (h p) (h '' K₁) (h '' K₂) := by
  obtain ⟨e, hp, hp0, hsq, hM, hKe, hK₁, hK₂, hd₁, hd₂⟩ := hK
  obtain ⟨e', hs, ht, he'⟩ := exists_chart_image hh.isEmbedding e ⟨p, hp⟩ (hpl e)
  have hi := hh.isEmbedding.injective
  refine ⟨e', hs ▸ mem_image_of_mem h hp, (he' p hp).trans hp0, ht ▸ hsq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hyN⟩
    rw [hs] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [he' x hx]
    exact hM x ⟨hx, hh.mem_iff.1 hyN⟩
  · rw [image_inter_source_of_image hi hs he', ht, hKe]
  · rw [image_inter_source_of_image hi hs he', ht, hK₁]
  · rw [image_inter_source_of_image hi hs he', ht, hK₂]
  · rw [hs, ← image_sdiff hi, ← image_sdiff hi, hd₁]
  · rw [hs, ← image_sdiff hi, ← image_sdiff hi, hd₂]

omit hh in
/-- The image of a disc is a disc. -/
theorem isDisk_image (hh : IsEmbedding h) {B C : Set S} (hB : IsDisk B C) :
    IsDisk (h '' B) (h '' C) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  exact ⟨h ∘ f, hh.comp hf, range_comp h f, image_comp h f _⟩

/-- The marked points in the image of a set are the images of its marked points. -/
theorem image_inter_marked (B : Set S) : h '' B ∩ N = h '' (B ∩ M) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hh.mem_iff.1 hy⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, hh.mem_iff.2 hx.2⟩

/-- The image of a loop that can be removed can be removed. -/
theorem isLoopRemoval_image {K K' P : Set S} (hK : IsLoopRemoval M K K' P) :
    IsLoopRemoval N (h '' K) (h '' K') (h '' P) := by
  obtain ⟨B, C, hB, hKC, hBK, hBM, hPC⟩ := hK
  have hi := hh.isEmbedding.injective
  exact ⟨h '' B, h '' C, isDisk_image hh.isEmbedding hB, by rw [hKC, image_union],
    by rw [← image_inter hi, hBK, image_empty], by rw [image_inter_marked hh, hBM],
    by rw [← image_inter hi, hPC, image_empty]⟩

/-- The image of a diagram with a monogon has a monogon. -/
theorem hasMonogon_image [CompactSpace S] [T2Space T] {K : Set S} (hK : HasMonogon M K) :
    HasMonogon N (h '' K) := by
  obtain ⟨B, C, K', p, hB, hK', hKC, hBK, hBM, hpC⟩ := hK
  have hi := hh.isEmbedding.injective
  refine ⟨h '' B, h '' C, h '' K', h p, isDisk_image hh.isEmbedding hB,
    (hK'.isCompact.image hh.isEmbedding.continuous).isClosed, by rw [hKC, image_union], ?_, ?_,
    mem_image_of_mem h hpC⟩
  · rw [← image_inter hi]
    exact (image_mono hBK).trans (image_singleton ..).subset
  · rw [image_inter_marked hh, hBM, image_singleton]

include hpl in
/-- The images of transverse sets are transverse. -/
theorem transverse_image {K₁ K₂ : Set S} (hK : Transverse M K₁ K₂) :
    Transverse N (h '' K₁) (h '' K₂) := by
  have hi := hh.isEmbedding.injective
  rw [Transverse, ← image_inter hi]
  constructor
  · rintro _ ⟨p, hp, rfl⟩ hpN
    obtain ⟨e, hpe, hp0, h₁, h₂⟩ := hK.1 p hp fun hpM => hpN (hh.mem_iff.2 hpM)
    obtain ⟨e', hs, ht, he'⟩ := exists_chart_image hh.isEmbedding e ⟨p, hpe⟩ (hpl e)
    exact ⟨e', hs ▸ mem_image_of_mem h hpe, (he' p hpe).trans hp0,
      by rw [image_inter_source_of_image hi hs he', ht, h₁],
      by rw [image_inter_source_of_image hi hs he', ht, h₂]⟩
  · rintro _ ⟨p, hp, rfl⟩ hpN
    obtain ⟨U, hU, hKU⟩ := hK.2 p hp (hh.mem_iff.1 hpN)
    rw [hh.isEmbedding.isInducing.nhds_eq_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    refine ⟨V, hV, ?_⟩
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxV⟩
      exact congrArg h (hKU.subset ⟨hx, hVU hxV⟩)
    · rintro rfl
      exact ⟨⟨p, hp, rfl⟩, mem_of_mem_nhds hV⟩

end

end Published2.MarkedSurface
