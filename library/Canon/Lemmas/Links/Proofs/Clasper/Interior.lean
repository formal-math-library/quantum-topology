import Canon.Bridge.Proofs.Clasper.Model.Forth
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Port.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.AkMonotone

/-!
# Graph claspers in the interior

A graph clasper in a 3-manifold with boundary lies in the interior.  The interior is the image of a
manifold without boundary under an open embedding, and a graph clasper is the same thing in the one
as in the other, for the descriptions by surfaces and for those by charts.

## Main definitions

* `Published.Links.Clasper.IsInteriorMap`: orientation-preserving diffeomorphisms onto the interior.
* `Published.Links.Clasper.IsInteriorMap.comapSurface`,
  `Published.Links.Clasper.IsInteriorMap.comapCharts`: the claspers in the source.
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Published.Links.Clasper

open _root_.Clasper
open Canon (standardOrientation PreservesOrientationAt)
open Canon.Clasper (Constituent IsPositiveEmbeddingOn edgeRegion edgeTurn)
open Canon.UnknotTube (V)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold (𝓡 3) ∞ X]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {oX : Manifold.Orientation (𝓡 3) X}
  {o : Manifold.Orientation I M} {ι : X → M} {γ : Set M}

/-- The map `ι` is an orientation-preserving diffeomorphism of a manifold without boundary onto the
interior of a manifold. -/
structure IsInteriorMap (oX : Manifold.Orientation (𝓡 3) X) (o : Manifold.Orientation I M)
    (ι : X → M) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) I ∞ ι
  isOpenEmbedding : IsOpenEmbedding ι
  range_eq : range ι = I.interior M
  preserves : oX.Preserves o ι

/-- The interior of an oriented manifold is an oriented manifold without boundary. -/
theorem exists_isInteriorMap.{u} {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] (o : Manifold.Orientation I M) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ChartedSpace V X)
      (_ : IsManifold (𝓡 3) ∞ X) (oX : Manifold.Orientation (𝓡 3) X) (ι : X → M),
      IsInteriorMap oX o ι := by
  obtain ⟨X, _, _, _, _, ι, hι, hιo, hιr⟩ := Port.exists_interiorManifold I M
  have hd : ∀ x, Bijective (mfderiv (𝓡 3) I ι x) := fun x =>
    ((hι x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hs : ContMDiff (𝓡 3) I 1 ι := hι.contMDiff.of_le (by simp)
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
    .ofOther (o.toOther.comap ι hs hd), ι, hι, hιo, hιr,
    (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (o.toOther.isOrientationPreserving_comap ι hs hd)⟩

/-- The pieces of a graph clasper lie in the interior. -/
theorem subset_interior (G : GraphClasper o γ) :
    (∀ l, G.leaf l ⊆ I.interior M) ∧ (∀ d, G.diskLeaf d ⊆ I.interior M) ∧
      (∀ v, G.node v ⊆ I.interior M) ∧ ∀ e, G.edge e ⊆ I.interior M := by
  obtain ⟨ends, twist, χ, -, h2, h3, h4, h5, h6, -⟩ := G.exists_atlas'
  have key : ∀ c, χ c '' chartDomain c ⊆ I.interior M := fun c => by
    rintro _ ⟨p, hp, rfl⟩
    exact (h2 c p hp).1
  refine ⟨fun l => ?_, fun d => ?_, fun v => ?_, fun e => ?_⟩
  · rw [h3 l]
    exact (image_mono (stdPiece_subset_chartDomain (.inl l))).trans (key _)
  · rw [h4 d]
    exact (image_mono (stdPiece_subset_chartDomain (.inr (.inl d)))).trans (key _)
  · rw [h5 v]
    exact (image_mono (stdPiece_subset_chartDomain (.inr (.inr v)))).trans (key _)
  · obtain ⟨x, hx⟩ := ends.surjective (e, false)
    have he := h6 x
    rw [hx] at he
    rw [he]
    exact (image_mono (slotRot_image_stdBand_subset_chartDomain x)).trans (key _)

namespace IsInteriorMap

variable (h : IsInteriorMap oX o ι)
include h

theorem bijective_mfderiv (x : X) : Bijective (mfderiv (𝓡 3) I ι x) :=
  ((h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective

theorem preservesOrientationAt (x : X) : PreservesOrientationAt oX.toOther o.toOther ι x :=
  (oX.preserves_toOther_iff o ι).2 h.preserves x

/-- A diffeomorphism with compact support of the source extends by the identity. -/
theorem exists_extend [T2Space M] (D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (hD : oX.Preserves oX D) {K : Set X}
    (hK : IsCompact K) (hDK : ∀ x ∉ K, D x = x) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, o.Preserves o Φ ∧ (∀ x, Φ (ι x) = ι (D x)) ∧ ∀ y ∉ ι '' K, Φ y = y := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Diffeomorph.refl I M ∞, o.preservesAt_id, fun x => isEmptyElim x, fun _ _ => rfl⟩
  obtain ⟨Φ, -, h1, -, h2⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ) h.isOpenEmbedding
    h.isLocalDiffeomorph.contMDiff h.bijective_mfderiv (g := fun _ => D)
    (D.contMDiff.comp contMDiff_snd) (fun _ => D.bijective)
    (fun _ x => ((D.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective) hK
    fun _ => hDK
  refine ⟨Φ 0, fun y => ?_, h1 0, h2 0⟩
  have hι : MDifferentiable (𝓡 3) I ι := h.isLocalDiffeomorph.mdifferentiable (by simp)
  by_cases hy : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hy
    have e : oX.PreservesAt o (Φ 0 ∘ ι) x :=
      (Manifold.Orientation.PreservesAt.comp (h.preserves (D x)) (hD x) (hι _)
        (D.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun p => (h1 0 p).symm)
    exact Manifold.Orientation.PreservesAt.of_comp_right (h.preserves x) e
      ((Φ 0).contMDiff.mdifferentiableAt (by simp)) (hι x)
  · refine (o.preservesAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [(hK.image h.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
      fun hm => hy (image_subset_range _ _ hm)] with z hz
    exact (h2 0 z hz).symm

variable [Nonempty X]

theorem apply_invFun {y : M} (hy : y ∈ I.interior M) : ι (invFun ι y) = y :=
  invFun_eq (h.range_eq ▸ hy : y ∈ range ι)

/-- A positive embedding into the target is one into the source. -/
theorem isPositiveEmbeddingOn_comp {U : Set V} (hU : IsOpen U) {e : V → M}
    (he : IsPositiveEmbeddingOn o.toOther U e) :
    IsPositiveEmbeddingOn oX.toOther U (invFun ι ∘ e) := by
  have hιe : ∀ p ∈ U, ι (invFun ι (e p)) = e p := fun p hp =>
    h.apply_invFun (he.isInteriorPoint hU hp)
  have hval : ι ∘ U.domRestrict (invFun ι ∘ e) = U.domRestrict e := funext fun p => hιe p p.2
  have hc : IsOpenEmbedding (U.domRestrict (invFun ι ∘ e)) :=
    .of_comp _ h.isOpenEmbedding (hval ▸ he.1)
  have heq : ∀ p ∈ U, ι ∘ invFun ι ∘ e =ᶠ[𝓝 p] e := fun p hp =>
    (hU.eventually_mem hp).mono hιe
  have hs : ∀ p ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFun ι ∘ e) p := fun p hp =>
    (h.isLocalDiffeomorph _).contMDiffAt_of_comp_o'
      ((continuousOn_iff_continuous_domRestrict.2 hc.continuous).continuousAt (hU.mem_nhds hp))
      ((he.contMDiffAt hU hp).congr_of_eventuallyEq (heq p hp))
  refine ⟨hc, fun p hp => (hs p hp).contMDiffWithinAt, finrank_euclideanSpace_fin, fun p hp =>
    Canon.isPositiveFrame_differential_single ?_⟩
  exact (h.preservesOrientationAt _).of_comp_left ((he.preservesOrientationAt hp).congr (heq p hp))
    ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp)) ((hs p hp).mdifferentiableAt (by simp))

theorem preimage_eq {S : Set M} (hS : S ⊆ I.interior M) : ι ⁻¹' S = invFun ι '' S := by
  ext x
  refine ⟨fun hx => ⟨ι x, hx, leftInverse_invFun h.isOpenEmbedding.injective x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rwa [mem_preimage, h.apply_invFun (hS hy)]

theorem injOn_invFun : InjOn (invFun ι) (I.interior M) := fun y hy z hz e => by
  rw [← h.apply_invFun hy, e, h.apply_invFun hz]

/-- The graph clasper in the source of an interior map with the same surface as one in the
target. -/
abbrev comapSurface (G : GraphClasper o γ) : GraphClasper oX (ι ⁻¹' γ) where
  numLeaves := G.numLeaves
  numDiskLeaves := G.numDiskLeaves
  numNodes := G.numNodes
  numEdges := G.numEdges
  leaf l := ι ⁻¹' G.leaf l
  diskLeaf d := ι ⁻¹' G.diskLeaf d
  node v := ι ⁻¹' G.node v
  edge e := ι ⁻¹' G.edge e
  exists_atlas' := by
    obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
    obtain ⟨h1, h2, h3, h4⟩ := subset_interior G
    refine ⟨ends, twist, fun c => invFun ι ∘ χ c, ?_⟩
    simp only [h.preimage_eq (h1 _), h.preimage_eq (h2 _), h.preimage_eq (h3 _),
      h.preimage_eq (h4 _)]
    have hs : ∀ y ∈ I.interior M, ContMDiffAt I (𝓡 3) ∞ (invFun ι) y := fun y hy =>
      (Manifold.contMDiffOn_invFun_of_isOpenEmbedding h.isOpenEmbedding
        h.isLocalDiffeomorph.contMDiff h.bijective_mfderiv).contMDiffAt
        (h.isOpenEmbedding.isOpen_range.mem_nhds (h.range_eq ▸ hy))
    refine hχ.mapOn (V := I.interior M) (fun c p hp => (hχ.2.1 c p hp).1) hs h.injOn_invFun
      (fun y hy => ?_) (fun y hy => BoundarylessManifold.isInteriorPoint) fun y hy => ?_
    · obtain ⟨x, rfl⟩ := h.range_eq ▸ hy
      have e : invFun ι ∘ ι = id := funext (leftInverse_invFun h.isOpenEmbedding.injective)
      exact Manifold.Orientation.PreservesAt.of_comp_right (h.preserves x) (e ▸ oX.preservesAt_id x)
        ((hs _ hy).mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorph x).mdifferentiableAt (by simp))
    · rw [mem_preimage, h.apply_invFun hy]

theorem image_comp_eq {U S : Set V} (hU : IsOpen U) (hS : S ⊆ U) {e : V → M}
    (he : IsPositiveEmbeddingOn o.toOther U e) : (invFun ι ∘ e) '' S = ι ⁻¹' (e '' S) := by
  rw [image_comp, h.preimage_eq]
  rintro _ ⟨p, hp, rfl⟩
  exact he.isInteriorPoint hU (hS hp)

theorem image_constituentChart (P : Canon.GraphClasper o.toOther) (v : Fin P.numConstituents)
    {S : Set V} (hS : S ⊆ (P.kind v).region) :
    (invFun ι ∘ P.constituentChart v) '' S = ι ⁻¹' (P.constituentChart v '' S) :=
  h.image_comp_eq (Constituent.isOpen_chartDomain _) (hS.trans (Constituent.region_subset_domain _))
    (P.constituentChart_isPositiveEmbeddingOn v)

theorem image_edgeChart (P : Canon.GraphClasper o.toOther) (e : Fin P.numEdges) (S : Set V) :
    (invFun ι ∘ P.edgeChart e) '' S = ι ⁻¹' (P.edgeChart e '' S) :=
  h.image_comp_eq isOpen_univ (subset_univ _) (P.edgeChart_isPositiveEmbeddingOn e)

/-- The graph clasper in the source of an interior map with the same charts as one in the target. -/
abbrev comapCharts (P : Canon.GraphClasper o.toOther) : Canon.GraphClasper oX.toOther where
  numConstituents := P.numConstituents
  numEdges := P.numEdges
  kind := P.kind
  endEquiv := P.endEquiv
  constituentChart v := invFun ι ∘ P.constituentChart v
  edgeChart e := invFun ι ∘ P.edgeChart e
  constituentChart_isPositiveEmbeddingOn v := h.isPositiveEmbeddingOn_comp
    (Constituent.isOpen_chartDomain _) (P.constituentChart_isPositiveEmbeddingOn v)
  edgeChart_isPositiveEmbeddingOn e :=
    h.isPositiveEmbeddingOn_comp isOpen_univ (P.edgeChart_isPositiveEmbeddingOn e)
  constituents_disjoint v w hvw := by
    show Disjoint _ _
    rw [h.image_constituentChart P v subset_rfl, h.image_constituentChart P w subset_rfl]
    exact (P.constituents_disjoint hvw).preimage ι
  edges_disjoint e f hef := by
    show Disjoint _ _
    rw [h.image_edgeChart, h.image_edgeChart]
    exact (P.edges_disjoint hef).preimage ι
  joined x := (P.joined x).imp fun _ hp p hpj => congrArg (invFun ι) (hp p hpj)
  inter_subset v e := by
    rw [h.image_constituentChart P v subset_rfl, h.image_edgeChart, ← preimage_inter]
    refine (preimage_mono (P.inter_subset v e)).trans ?_
    simp only [preimage_iUnion]
    refine iUnion₂_mono fun j _ => (h.image_constituentChart P v ?_).ge
    refine turn_image_subset_region j fun p hp => ⟨⟨⟨?_, hp.1.2⟩, hp.2⟩, ?_⟩
    · linarith [hp.1.1]
    · show 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2
      nlinarith [hp.1.1]

theorem disjoint_preimage_iff {S : Set M} (hS : S ⊆ I.interior M) :
    Disjoint (ι ⁻¹' S) (ι ⁻¹' γ) ↔ Disjoint S γ := by
  refine ⟨fun hd => disjoint_left.2 fun y hy hyγ => ?_, fun hd => hd.preimage ι⟩
  have e := h.apply_invFun (hS hy)
  exact disjoint_left.1 hd (show ι (invFun ι y) ∈ S by rwa [e]) (show ι (invFun ι y) ∈ γ by rwa [e])

variable (P : Canon.GraphClasper o.toOther)

theorem diskLeafMeets_comapCharts (v : Fin P.numConstituents) (hv : P.kind v = .diskLeaf)
    (A : Finset (ℝ × ℝ)) :
    (h.comapCharts P).DiskLeafMeets (ι ⁻¹' γ) v A ↔ P.DiskLeafMeets γ v A := by
  refine and_congr_right fun _ => forall₂_congr fun p hp => iff_congr ?_ Iff.rfl
  have hp' : P.constituentChart v p ∈ I.interior M :=
    (P.constituentChart_isPositiveEmbeddingOn v).isInteriorPoint
      (Constituent.isOpen_chartDomain _) (by rw [hv]; trivial)
  show ι (invFun ι (P.constituentChart v p)) ∈ γ ↔ _
  rw [h.apply_invFun hp']

theorem isFor_comapCharts : (h.comapCharts P).IsFor (ι ⁻¹' γ) ↔ P.IsFor γ := by
  have he : ∀ e, P.edgeChart e '' edgeRegion ⊆ I.interior M := fun e y hy =>
    P.isInteriorPoint_of_mem_region (.inr (mem_iUnion.2 ⟨e, hy⟩))
  have hv : ∀ v, P.constituentChart v '' (P.kind v).region ⊆ I.interior M := fun v y hy =>
    P.isInteriorPoint_of_mem_region (.inl (mem_iUnion.2 ⟨v, hy⟩))
  refine and_congr (forall_congr' fun e => ?_) (forall_congr' fun v => and_congr
    (forall_congr' fun hk => exists_congr fun A => h.diskLeafMeets_comapCharts P v hk A)
    (forall_congr' fun hk => ?_))
  · rw [← h.disjoint_preimage_iff (he e), ← h.image_edgeChart]
  · rw [← h.disjoint_preimage_iff (hv v), ← h.image_constituentChart P v subset_rfl]

theorem image_halfEdgeImage_comapCharts (i : Fin P.numEdges × Bool) {S : Set V}
    (hS : S ⊆ Constituent.leaf.region) :
    ι '' (h.comapCharts P).halfEdgeImage i S = P.halfEdgeImage i S := by
  have key : ∀ {A : Set M}, A ⊆ I.interior M → ι '' (ι ⁻¹' A) = A := fun hA =>
    image_preimage_eq_of_subset (h.range_eq ▸ hA)
  have hv := turn_image_subset_region (P.endEquiv.symm i).2 hS
  rw [Canon.GraphClasper.halfEdgeImage, Canon.GraphClasper.halfEdgeImage,
    h.image_constituentChart P _ hv, h.image_edgeChart, image_union, key, key]
  · rintro _ ⟨p, -, rfl⟩
    exact (P.edgeChart_isPositiveEmbeddingOn i.1).isInteriorPoint isOpen_univ (mem_univ p)
  · exact (image_mono hv).trans fun y hy =>
      P.isInteriorPoint_of_mem_region (.inl (mem_iUnion.2 ⟨_, hy⟩))

theorem comapCharts_map (P : Canon.GraphClasper oX.toOther) :
    h.comapCharts (P.map h.isOpenEmbedding h.isLocalDiffeomorph.contMDiff
      h.preservesOrientationAt) = P := by
  have e : ∀ f : V → X, invFun ι ∘ ι ∘ f = f := fun f =>
    funext fun p => leftInverse_invFun h.isOpenEmbedding.injective (f p)
  simp only [comapCharts, Canon.GraphClasper.map, e]

theorem comapSurface_map (G : GraphClasper oX (ι ⁻¹' γ)) :
    h.comapSurface (G.map o γ ι h.isLocalDiffeomorph.contMDiff h.isOpenEmbedding.injective
      h.preserves (fun x => h.range_eq ▸ mem_range_self x) fun _ => Iff.rfl) = G := by
  simp only [comapSurface, GraphClasper.map, preimage_image_eq _ h.isOpenEmbedding.injective]

end IsInteriorMap

end Published.Links.Clasper
