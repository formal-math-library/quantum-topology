/-
Ribbon graphs pushed forward by embeddings of open sets.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.CubeSquash
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Ribbon graphs pushed forward by embeddings of open sets

An orientation-preserving embedding of an open set `U` of a manifold carries the ribbon graphs in
`U` to ribbon graphs, loose moves in `U` to loose moves and skein relations in `U` to skein
relations, the cube being squashed into `U`. So it pulls invariants on regions back to invariants
on `U`.

## Main definitions

* `LatticeConjectures.Skein.IsRegionEmbedding`: an orientation-preserving embedding of an open
  set of a manifold.
* `LatticeConjectures.Skein.pushGraph`: the image of a ribbon graph.

## Main results

* `LatticeConjectures.Skein.IsRegionEmbedding.isImage_pushGraph`: the image graph exists.
* `LatticeConjectures.Skein.IsRegionEmbedding.isRelationInstance_pushGraph`: images of skein
  relations.
* `LatticeConjectures.Skein.IsRegionInvariant.comp_pushGraph`: invariants pulled back.
* `LatticeConjectures.Skein.IsSpaceChart.isRegionEmbedding`,
  `LatticeConjectures.Skein.IsSpaceChart.isRegionEmbedding_invFunOn`: charts and their inverses.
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
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {Φ : M → M'} {U : Set M}

/-- An orientation-preserving embedding of an open set of an oriented manifold. -/
structure IsRegionEmbedding (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M')
    (Φ : M → M') (U : Set M) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I I' ∞ Φ U
  injOn : InjOn Φ U
  preservesAt : ∀ x ∈ U, o.PreservesAt o' Φ x

/-- The map of an embedding is differentiable at the points of its domain. -/
theorem IsRegionEmbedding.mdifferentiableAt (hΦ : IsRegionEmbedding o o' Φ U) {x : M}
    (hx : x ∈ U) : MDifferentiableAt I I' Φ x :=
  (hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

/-- A chart followed by an embedding is a chart, on the part that the chart sends into the
domain of the embedding. -/
theorem IsRegionEmbedding.comp_isSpaceChart (hΦ : IsRegionEmbedding o o' Φ U)
    {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ N) :
    IsSpaceChart o' (Φ ∘ ψ) (N ∩ ψ ⁻¹' U) where
  isOpen := hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hΦ.isOpen
  contMDiffOn := hΦ.contMDiffOn.comp (hψ.contMDiffOn.mono inter_subset_left) inter_subset_right
  injOn := fun _ ha _ hb e => hψ.injOn ha.1 hb.1 (hΦ.injOn ha.2 hb.2 e)
  preservesAt p hp := (hΦ.preservesAt _ hp.2).comp (hψ.preservesAt p hp.1)
    (hΦ.mdifferentiableAt hp.2) (hψ.mdifferentiableAt hp.1)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An embedding carries every ribbon graph in its domain to a ribbon graph. -/
theorem IsRegionEmbedding.exists_isImage (hΦ : IsRegionEmbedding o o' Φ U) {T : InManifold C o}
    (hT : T.support ⊆ U) :
    ∃ T' : InManifold C o', InManifold.IsImage (C := C) (o := o) (o' := o') Φ T T' := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨InManifold.void o', by simp [InManifold.IsImage, InManifold.void]⟩
  have hN : shapePoints P.diagram.shape ⊆ P.nhd ∩ P.chart ⁻¹' U := fun p hp =>
    ⟨P.support_subset_nhd hp, hT (P.support_graph.symm ▸ mem_image_of_mem _ hp)⟩
  obtain ⟨T', hT'⟩ := exists_looseGraph (hΦ.comp_isSpaceChart (isSpaceChart_drawing P))
    P.diagram.isLoose_shape hN
  rw [Figure.image_comp P.chart Φ _
    (fun z hz => (isSpaceChart_drawing P).mdifferentiableAt (hN (fst_mem_shapePoints hz)).1)
    (fun z hz => hΦ.mdifferentiableAt (hN (fst_mem_shapePoints hz)).2)] at hT'
  exact ⟨T', Prod.mk.inj hT'⟩

open scoped Classical in
/-- The image of a ribbon graph under a map, the empty graph when there is none. -/
def pushGraph (Φ : M → M') (T : InManifold C o) : InManifold C o' :=
  if h : ∃ T' : InManifold C o', InManifold.IsImage (C := C) (o := o) (o' := o') Φ T T'
    then h.choose else InManifold.void o'

/-- The image of a graph is unique. -/
theorem pushGraph_eq {T : InManifold C o} {T' : InManifold C o'}
    (h : InManifold.IsImage (C := C) (o := o) (o' := o') Φ T T') : pushGraph Φ T = T' := by
  have he : ∃ T' : InManifold C o', InManifold.IsImage (C := C) (o := o) (o' := o') Φ T T' :=
    ⟨T', h⟩
  rw [pushGraph, dif_pos he]
  exact InManifold.ext_figure (Prod.ext (he.choose_spec.1.trans h.1.symm)
    (he.choose_spec.2.trans h.2.symm))

/-- An embedding carries a ribbon graph in its domain onto the image graph. -/
theorem IsRegionEmbedding.isImage_pushGraph (hΦ : IsRegionEmbedding o o' Φ U) {T : InManifold C o}
    (hT : T.support ⊆ U) :
    InManifold.IsImage (C := C) (o := o) (o' := o') Φ T (pushGraph Φ T) := by
  obtain ⟨T', hT'⟩ := hΦ.exists_isImage hT
  rwa [pushGraph_eq hT']

/-- The figure of the image of a graph is the image of its figure. -/
theorem IsRegionEmbedding.figure_pushGraph_eq_map (hΦ : IsRegionEmbedding o o' Φ U)
    {T : InManifold C o} (hT : T.support ⊆ U) :
    InManifold.figure (C := C) (o := o') (pushGraph Φ T) =
      ManifoldFigure.map I' Φ (InManifold.figure (C := C) (o := o) T) :=
  Prod.ext (hΦ.isImage_pushGraph hT).1 (hΦ.isImage_pushGraph hT).2

/-- The figure of the image of a graph drawn by loose data in a chart. -/
theorem IsRegionEmbedding.figure_pushGraph (hΦ : IsRegionEmbedding o o' Φ U) {T : InManifold C o}
    {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ N) {S : Shape C}
    (hN : shapePoints S ⊆ N) (hU : ψ '' shapePoints S ⊆ U)
    (h : T.figure = Figure.image I ψ (shapeFigure S)) :
    (pushGraph (o' := o') Φ T).figure = Figure.image I' (Φ ∘ ψ) (shapeFigure S) := by
  rw [hΦ.figure_pushGraph_eq_map (T := T) ((support_of_figure_eq h).trans_subset hU),
    Figure.image_comp ψ Φ _ (fun z hz => hψ.mdifferentiableAt (hN (fst_mem_shapePoints hz)))
    (fun z hz => hΦ.mdifferentiableAt (hU (mem_image_of_mem ψ (fst_mem_shapePoints hz)))), h]
  rfl

/-- The points of the image of a graph are the images of its points. -/
theorem IsRegionEmbedding.support_pushGraph (hΦ : IsRegionEmbedding o o' Φ U)
    {T : InManifold C o} (hT : T.support ⊆ U) :
    (pushGraph (o' := o') Φ T).support = Φ '' T.support := by
  obtain ⟨h1, h2⟩ := hΦ.isImage_pushGraph hT
  rw [InManifold.support_eq_figure, InManifold.support_eq_figure, h1, h2]
  simp only [image_union, image_iUnion, image_image, biUnion_image, ← range_comp, Function.comp_def]

/-- **The image of a loose move** in the domain of an embedding is a loose move. -/
theorem IsLooseMove.pushGraph {T T' : InManifold C o} (h : IsLooseMove U T T')
    (hΦ : IsRegionEmbedding o o' Φ U) {V : Set M'} (hV : MapsTo Φ U V) :
    IsLooseMove V (Skein.pushGraph (o' := o') Φ T) (Skein.pushGraph (o' := o') Φ T') := by
  obtain ⟨ψ, N, F, hψ, hF, h0, h1⟩ := h
  refine ⟨Φ ∘ ψ, _, F, hΦ.comp_isSpaceChart hψ, fun t ht => ⟨fun p hp => ⟨(hF t ht).1 hp,
    (hF t ht).2 (mem_image_of_mem ψ hp)⟩, ?_⟩,
    hΦ.figure_pushGraph hψ (hF 0 (left_mem_Icc.2 zero_le_one)).1
      (hF 0 (left_mem_Icc.2 zero_le_one)).2 h0,
    hΦ.figure_pushGraph hψ (hF 1 (right_mem_Icc.2 zero_le_one)).1
      (hF 1 (right_mem_Icc.2 zero_le_one)).2 h1⟩
  rw [image_comp]
  exact (hV.mono_left (hF t ht).2).image_subset

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- The part in the image of a set of the image of a figure, for a map injective on a set that
contains the figure and the set. -/
theorem part_map_of_injOn (hΦ : InjOn Φ U) {F : ManifoldFigure C I M}
    (hF : Sigma.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1 ⊆ U) {K : Set M} (hK : K ⊆ U) :
    (F.map I' Φ).part (Φ '' K) = (F.part K).map I' Φ ∧
      (F.map I' Φ).part (Φ '' K)ᶜ = (F.part Kᶜ).map I' Φ := by
  have hz : ∀ z ∈ F.1, z.1 ∈ U := fun z hz => hF (.inl (mem_image_of_mem _ hz))
  have hw : ∀ w ∈ F.2, ∀ q, w.1 q ∈ U := fun w hw q =>
    hF (.inr (mem_biUnion hw (mem_range_self q)))
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · ext z'
    constructor
    · rintro ⟨⟨z, hzF, rfl⟩, hzK⟩
      exact ⟨z, ⟨hzF, (hΦ.mem_image_iff hK (hz z hzF)).1 hzK⟩, rfl⟩
    · rintro ⟨z, ⟨hzF, hzK⟩, rfl⟩
      exact ⟨⟨z, hzF, rfl⟩, mem_image_of_mem Φ hzK⟩
  · ext w'
    constructor
    · rintro ⟨⟨w, hwF, rfl⟩, y, ⟨q, rfl⟩, hy⟩
      exact ⟨w, ⟨hwF, w.1 q, mem_range_self q, (hΦ.mem_image_iff hK (hw w hwF q)).1 hy⟩, rfl⟩
    · rintro ⟨w, ⟨hwF, y, ⟨q, rfl⟩, hy⟩, rfl⟩
      exact ⟨⟨w, hwF, rfl⟩, Φ (w.1 q), ⟨q, rfl⟩, mem_image_of_mem Φ hy⟩
  · ext z'
    constructor
    · rintro ⟨⟨z, hzF, rfl⟩, hzK⟩
      exact ⟨z, ⟨hzF, fun h => hzK (mem_image_of_mem Φ h)⟩, rfl⟩
    · rintro ⟨z, ⟨hzF, hzK⟩, rfl⟩
      exact ⟨⟨z, hzF, rfl⟩, fun h => hzK ((hΦ.mem_image_iff hK (hz z hzF)).1 h)⟩
  · ext w'
    constructor
    · rintro ⟨⟨w, hwF, rfl⟩, y, ⟨q, rfl⟩, hy⟩
      exact ⟨w, ⟨hwF, w.1 q, mem_range_self q, fun h => hy (mem_image_of_mem Φ h)⟩, rfl⟩
    · rintro ⟨w, ⟨hwF, y, ⟨q, rfl⟩, hy⟩, rfl⟩
      exact ⟨⟨w, hwF, rfl⟩, Φ (w.1 q), ⟨q, rfl⟩,
        fun h => hy ((hΦ.mem_image_iff hK (hw w hwF q)).1 h)⟩

/-- An oriented cube in the domain of an embedding has an image cube, which is the composite
near the closed cube. -/
theorem IsRegionEmbedding.exists_orientedCube (hΦ : IsRegionEmbedding o o' Φ U)
    {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β) (hU : β '' Icc 0 1 ⊆ U) :
    ∃ β', IsOrientedCube o' β' ∧ (∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β' =ᶠ[𝓝 p] Φ ∘ β) := by
  obtain ⟨s, hs, hdet, hid, hsW⟩ :=
    exists_cubeSquash (hΦ.isOpen.preimage hβ.1.continuous) (image_subset_iff.1 hU)
  have hev : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, (Φ ∘ β) ∘ s =ᶠ[𝓝 p] Φ ∘ β := fun p hp =>
    (hid p hp).fun_comp _
  have hd : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I' (Φ ∘ β) (s x) := fun x =>
    (hΦ.mdifferentiableAt (hsW x)).comp (s x) ((hβ.1 _).mdifferentiableAt (by simp))
  refine ⟨(Φ ∘ β) ∘ s, ⟨fun x => ?_, fun x => ?_, fun a ha b hb e => ?_⟩, hev⟩
  · exact ((hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen.mem_nhds (hsW x))).comp (s x) (hβ.1 _)).comp x
      hs.contMDiff.contMDiffAt
  · exact ((hΦ.preservesAt _ (hsW x)).comp (hβ.2.1 (s x)) (hΦ.mdifferentiableAt (hsW x))
      ((hβ.1 _).mdifferentiableAt (by simp))).comp (preservesAt_space_of_det3_pos (hdet x)) (hd x)
        (hs.differentiable (by simp) x).mdifferentiableAt
  · rw [(hev a ha).self_of_nhds, (hev b hb).self_of_nhds] at e
    exact hβ.2.2 ha hb (hΦ.injOn (hU (mem_image_of_mem β ha)) (hU (mem_image_of_mem β hb)) e)

/-- The stage at a time in `[0, 1]` of a family of embeddings is an embedding. -/
theorem IsEmbeddingFamily.isRegionEmbedding {Φ : ℝ → M → M} (hF : IsEmbeddingFamily o U Φ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsRegionEmbedding o o (Φ t) U :=
  ⟨hF.isOpen, fun x hx => ((hF.contMDiffAt t ht x hx).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt, hF.injOn t ht,
    hF.preservesAt t ht⟩

/-- A graph is loosely isotopic to its image under the last stage of a family of embeddings. -/
theorem IsEmbeddingFamily.isLooseIsotopic_pushGraph [CompleteSpace E] {Φ : ℝ → M → M}
    (hF : IsEmbeddingFamily o U Φ) {T : InManifold C o} (hT : T.support ⊆ U) {V : Set M}
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, Φ t '' T.support ⊆ V) :
    IsLooseIsotopic V T (Skein.pushGraph (Φ 1) T) :=
  hF.isLooseIsotopic_of_isImage hT hV
    ((hF.isRegionEmbedding (right_mem_Icc.2 zero_le_one)).isImage_pushGraph hT)

variable [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The image of a skein relation** in the domain of an embedding is a skein relation. -/
theorem IsRegionEmbedding.isRelationInstance_pushGraph (hΦ : IsRegionEmbedding o o' Φ U) {n : ℕ}
    {c : Fin n → k} {T : Fin n → InManifold C o} {β : ℝ × ℝ × ℝ → M}
    {A B : FreeMonoidalCategory (C × Bool)} {D : Fin n → RibbonDiagramB C A B}
    (h : IsRelationInstance θ o c T β D) (hT : ∀ i, (T i).support ⊆ U)
    (hβ : β '' Icc 0 1 ⊆ U) :
    ∃ β' : ℝ × ℝ × ℝ → M', β' '' Icc 0 1 = Φ '' (β '' Icc 0 1) ∧
      IsRelationInstance θ o' c (fun i => pushGraph Φ (T i)) β' D := by
  obtain ⟨hθ, hcube, hout, hin, hsum⟩ := h
  obtain ⟨β', hβ', hev⟩ := hΦ.exists_orientedCube hcube hβ
  have him : β' '' Icc 0 1 = Φ '' (β '' Icc 0 1) := by
    rw [← image_comp]
    exact image_congr fun p hp => (hev p hp).self_of_nhds
  have hfig := fun i => hΦ.figure_pushGraph_eq_map (hT i)
  have hsub : ∀ i, Sigma.fst '' (T i).figure.1 ∪ ⋃ w ∈ (T i).figure.2, range w.1 ⊆ U := fun i =>
    (InManifold.support_eq_figure (T i)).symm.trans_subset (hT i)
  refine ⟨β', him, hθ, hβ', fun i j => ?_, fun i => ?_, hsum⟩
  · simp only [hfig, him]
    rw [(part_map_of_injOn hΦ.injOn (hsub i) hβ).2, (part_map_of_injOn hΦ.injOn (hsub j) hβ).2,
      hout i j]
  · simp only [hfig, him]
    rw [(part_map_of_injOn hΦ.injOn (hsub i) hβ).1, hin i]
    have hD : ∀ p ∈ Prod.fst '' (D i).figure.1 ∪ ⋃ w ∈ (D i).figure.2, range w.1,
        p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
      obtain ⟨Λ, hΛ⟩ := RibbonDiagramB.isDrawn (D i)
      rw [← hΛ]
      rintro _ (⟨z, hz, rfl⟩ | hp)
      · exact Λ.figure_subset_cube.1 z hz
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp
        exact interior_subset (openCube_subset_interior_cube (Λ.figure_subset_cube.2 w hw q))
    rw [image_eq_of_eventuallyEq fun p hp => hev p (hD p hp)]
    exact (Figure.image_comp β Φ (D i).figure
      (fun z _ => (hcube.1 z.1).mdifferentiableAt (by simp))
      (fun z hz => hΦ.mdifferentiableAt
        (hβ (mem_image_of_mem β (hD _ (.inl (mem_image_of_mem _ hz))))))).symm

/-- **Invariants pulled back**: an invariant on `V` gives one on the domain of an embedding
into `V`. -/
theorem IsRegionInvariant.comp_pushGraph {X : Type*} [AddCommGroup X] [Module k X]
    {f : InManifold C o' → X} {V : Set M'} (hf : IsRegionInvariant k θ V f)
    (hΦ : IsRegionEmbedding o o' Φ U) (hV : MapsTo Φ U V) :
    IsRegionInvariant k θ U fun T : InManifold C o => f (Skein.pushGraph Φ T) where
  map_move T T' h := hf.map_move _ _ (h.pushGraph hΦ hV)
  map_relation n c T β A B D hD hT hβ := by
    obtain ⟨β', him, h⟩ := hΦ.isRelationInstance_pushGraph hD hT hβ
    refine hf.map_relation n c _ β' A B D h (fun i => ?_) ?_
    · rw [hΦ.support_pushGraph (hT i)]
      exact (hV.mono_left (hT i)).image_subset
    · rw [him]
      exact (hV.mono_left hβ).image_subset

variable {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

/-- A chart of space is an embedding of its domain. -/
theorem IsSpaceChart.isRegionEmbedding (hψ : IsSpaceChart o ψ N) :
    IsRegionEmbedding spaceManifoldOrientation o ψ N :=
  ⟨hψ.isOpen, hψ.contMDiffOn, hψ.injOn, hψ.preservesAt⟩

/-- The inverse of a chart of space is an embedding of its image. -/
theorem IsSpaceChart.isRegionEmbedding_invFunOn [CompleteSpace E] (hψ : IsSpaceChart o ψ N) :
    IsRegionEmbedding o spaceManifoldOrientation (invFunOn ψ N) (ψ '' N) where
  isOpen := hψ.inverse.1
  contMDiffOn := hψ.inverse.2
  injOn _ ha _ hb e := by rw [← invFunOn_eq ha, ← invFunOn_eq hb, e]
  preservesAt := by
    rintro _ ⟨p, hp, rfl⟩
    refine Manifold.Orientation.PreservesAt.of_comp_right (hψ.preservesAt p hp)
      ((Manifold.Orientation.preservesAt_id spaceManifoldOrientation p).congr_of_eventuallyEq ?_)
      ((hψ.inverse.2.contMDiffAt (hψ.inverse.1.mem_nhds (mem_image_of_mem ψ hp))
        ).mdifferentiableAt (by simp)) (hψ.mdifferentiableAt hp)
    exact Filter.eventually_of_mem (hψ.isOpen.mem_nhds hp) fun z hz =>
      (hψ.injOn.leftInvOn_invFunOn hz).symm

end LatticeConjectures.Skein
