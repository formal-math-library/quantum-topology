/-
The union of disjoint ribbon graphs of a manifold.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.ShapeUnion
import Canon.Lemmas.Skein.RibbonSkein.Isotopy
import Canon.Lemmas.Skein.RibbonSkein.Local
import Mathlib.Topology.Separation.Hausdorff

/-!
# The union of disjoint ribbon graphs

In a Hausdorff manifold two ribbon graphs without common points form one ribbon graph: their
charts, restricted to disjoint neighbourhoods, are carried into two disjoint boxes of space and
glued. The union with a fixed graph turns loose moves and skein relations off that graph into
loose moves and skein relations, so it turns invariants into invariants.

## Main definitions

* `LatticeConjectures.Skein.unionGraph`: the union of two graphs.

## Main results

* `LatticeConjectures.Skein.figure_unionGraph`: the figure of the union.
* `LatticeConjectures.Skein.IsLooseMove.unionGraph`: a loose move off a graph, united with it.
* `LatticeConjectures.Skein.IsRegionInvariant.comp_unionGraph`: an invariant of the union with a
  fixed graph is an invariant off that graph.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ ψ' : ℝ × ℝ × ℝ → M}
  {N N' : Set (ℝ × ℝ × ℝ)}

/-- Two charts with disjoint domains and disjoint images form one chart. -/
theorem IsSpaceChart.exists_union (hψ : IsSpaceChart o ψ N) (hψ' : IsSpaceChart o ψ' N')
    (hd : Disjoint N N') (hdim : Disjoint (ψ '' N) (ψ' '' N')) :
    ∃ χ : ℝ × ℝ × ℝ → M, IsSpaceChart o χ (N ∪ N') ∧ (∀ p ∈ N, χ =ᶠ[𝓝 p] ψ) ∧
      ∀ p ∈ N', χ =ᶠ[𝓝 p] ψ' := by
  classical
  let χ : ℝ × ℝ × ℝ → M := fun y => if y ∈ N then ψ y else ψ' y
  have h1 : ∀ p ∈ N, χ =ᶠ[𝓝 p] ψ := fun p hp =>
    eventuallyEq_of_mem (hψ.isOpen.mem_nhds hp) fun y hy => if_pos hy
  have h2 : ∀ p ∈ N', χ =ᶠ[𝓝 p] ψ' := fun p hp =>
    eventuallyEq_of_mem (hψ'.isOpen.mem_nhds hp) fun y hy => if_neg (disjoint_right.1 hd hy)
  refine ⟨χ, ⟨hψ.isOpen.union hψ'.isOpen, ?_, ?_, ?_⟩, h1, h2⟩
  · rintro p (hp | hp)
    · exact ((hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hp)).congr_of_eventuallyEq
        (h1 p hp)).contMDiffWithinAt
    · exact ((hψ'.contMDiffOn.contMDiffAt (hψ'.isOpen.mem_nhds hp)).congr_of_eventuallyEq
        (h2 p hp)).contMDiffWithinAt
  · rintro x (hx | hx) y (hy | hy) he
    · exact hψ.injOn hx hy (by rwa [(h1 x hx).self_of_nhds, (h1 y hy).self_of_nhds] at he)
    · rw [(h1 x hx).self_of_nhds, (h2 y hy).self_of_nhds] at he
      exact absurd (he ▸ mem_image_of_mem ψ hx) (disjoint_right.1 hdim (mem_image_of_mem ψ' hy))
    · rw [(h2 x hx).self_of_nhds, (h1 y hy).self_of_nhds] at he
      exact absurd (he ▸ mem_image_of_mem ψ' hx) (disjoint_left.1 hdim (mem_image_of_mem ψ hy))
    · exact hψ'.injOn hx hy (by rwa [(h2 x hx).self_of_nhds, (h2 y hy).self_of_nhds] at he)
  · rintro p (hp | hp)
    · exact (hψ.preservesAt p hp).congr_of_eventuallyEq (h1 p hp).symm
    · exact (hψ'.preservesAt p hp).congr_of_eventuallyEq (h2 p hp).symm

/-- A map of space which, followed by a chart, agrees with another chart near given points. -/
structure IsCarriedNear (χ : ℝ × ℝ × ℝ → M) (N'' : Set (ℝ × ℝ × ℝ))
    (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ψ : ℝ × ℝ × ℝ → M) (K : Set (ℝ × ℝ × ℝ)) : Prop where
  contDiff : ContDiff ℝ ∞ Θ
  injective : Function.Injective Θ
  det3_pos : ∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
    (fderiv ℝ Θ x (0, 0, 1))
  mem : ∀ p ∈ K, Θ p ∈ N''
  eventuallyEq : ∀ p ∈ K, χ ∘ Θ =ᶠ[𝓝 p] ψ

/-- **Two compact pieces of charts in one chart.** Compact sets in the domains of two charts with
disjoint images are carried by maps of space with disjoint ranges into the domain of one chart,
which there agrees with the two. -/
theorem exists_chart_pair [T2Space M] (hψ : IsSpaceChart o ψ N) (hψ' : IsSpaceChart o ψ' N')
    {K K' : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKN : K ⊆ N) (hK' : IsCompact K')
    (hK'N : K' ⊆ N') (hd : Disjoint (ψ '' K) (ψ' '' K')) :
    ∃ (χ : ℝ × ℝ × ℝ → M) (N'' : Set (ℝ × ℝ × ℝ)) (Θ Θ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      IsSpaceChart o χ N'' ∧ IsCarriedNear χ N'' Θ ψ K ∧ IsCarriedNear χ N'' Θ' ψ' K' ∧
        Disjoint (range Θ) (range Θ') := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hK₁, hK₂, hU⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono hKN))
    (hK'.image_of_continuousOn (hψ'.contMDiffOn.continuousOn.mono hK'N)) hd
  let Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := squashSpace 1
  let Θ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => squashSpace 1 x + (2, 0, 0)
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcd : ContDiff ℝ ∞ Θ := contDiff_squash 1
  have hcd' : ContDiff ℝ ∞ Θ' := (contDiff_squash 1).add contDiff_const
  have hdet : ∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
      (fderiv ℝ Θ x (0, 0, 1)) := fun x => (fderiv_squashSpace one x).1
  have hdet' : ∀ x, 0 < det3 (fderiv ℝ Θ' x (1, 0, 0)) (fderiv ℝ Θ' x (0, 1, 0))
      (fderiv ℝ Θ' x (0, 0, 1)) := fun x => by
    simp only [Θ', fderiv_add_const]
    exact hdet x
  have hinj : Function.Injective Θ := injective_squashSpace_one
  have hinj' : Function.Injective Θ' := fun x y h => hinj (add_right_cancel h)
  have hrange : Disjoint (range Θ) (range Θ') := disjoint_left.2 fun y hy hy' => by
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', hx'⟩ := hy'
    have h : (Θ x).1 = (squashSpace 1 x').1 + 2 := (congrArg Prod.fst hx').symm
    linarith [(squashSpace_mem_openCube one (x := x) (.inr rfl)).1.1.2,
      (squashSpace_mem_openCube one (x := x') (.inr rfl)).1.1.1]
  have hO : IsOpen (N ∩ ψ ⁻¹' U₁) :=
    hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hU₁
  have hO' : IsOpen (N' ∩ ψ' ⁻¹' U₂) :=
    hψ'.contMDiffOn.continuousOn.isOpen_inter_preimage hψ'.isOpen hU₂
  have h₁ := (hψ.mono hO inter_subset_left).comp_invFunOn hcd.contDiffOn hinj.injOn
    fun x _ => hdet x
  have h₂ := (hψ'.mono hO' inter_subset_left).comp_invFunOn hcd'.contDiffOn hinj'.injOn
    fun x _ => hdet' x
  have hdom : Disjoint (Θ '' (N ∩ ψ ⁻¹' U₁)) (Θ' '' (N' ∩ ψ' ⁻¹' U₂)) :=
    hrange.mono (image_subset_range _ _) (image_subset_range _ _)
  obtain ⟨χ, hχ, e₁, e₂⟩ := h₁.exists_union h₂ hdom (hU.mono
    (image_subset_iff.2 fun y hy => (invFunOn_mem hy).2)
    (image_subset_iff.2 fun y hy => (invFunOn_mem hy).2))
  refine ⟨χ, _, Θ, Θ', hχ, ⟨hcd, hinj, hdet, fun p hp => ?_, fun p hp => ?_⟩,
    ⟨hcd', hinj', hdet', fun p hp => ?_, fun p hp => ?_⟩, hrange⟩
  · exact Or.inl (mem_image_of_mem _ ⟨hKN hp, hK₁ (mem_image_of_mem ψ hp)⟩)
  · have hpO : p ∈ N ∩ ψ ⁻¹' U₁ := ⟨hKN hp, hK₁ (mem_image_of_mem ψ hp)⟩
    filter_upwards [(hcd.continuous.tendsto p).eventually (e₁ _ (mem_image_of_mem _ hpO)),
      hO.mem_nhds hpO] with x hx hxO
    exact hx.trans (congrArg ψ (hinj.injOn.leftInvOn_invFunOn hxO))
  · exact Or.inr (mem_image_of_mem _ ⟨hK'N hp, hK₂ (mem_image_of_mem ψ' hp)⟩)
  · have hpO : p ∈ N' ∩ ψ' ⁻¹' U₂ := ⟨hK'N hp, hK₂ (mem_image_of_mem ψ' hp)⟩
    filter_upwards [(hcd'.continuous.tendsto p).eventually (e₂ _ (mem_image_of_mem _ hpO)),
      hO'.mem_nhds hpO] with x hx hxO
    exact hx.trans (congrArg ψ' (hinj'.injOn.leftInvOn_invFunOn hxO))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Moved data in the joint chart have the image of the data under their chart. -/
theorem IsCarriedNear.image_shapeFigure {χ : ℝ × ℝ × ℝ → M} {N'' K : Set (ℝ × ℝ × ℝ)}
    {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsCarriedNear χ N'' Θ ψ K) (hχ : IsSpaceChart o χ N'')
    {S : Shape C} (hS : S.IsLoose) (hSK : shapePoints S ⊆ K) :
    Figure.image I χ (shapeFigure (S.move Θ)) = Figure.image I ψ (shapeFigure S) :=
  image_shapeFigure_move_eq hS (fun p hp => hχ.mdifferentiableAt (h.mem p (hSK hp)))
    (fun p _ => h.contDiff.differentiable (by simp) p) fun p hp => h.eventuallyEq p (hSK hp)

/-- **Disjoint graphs form a graph.** -/
theorem exists_union [T2Space M] {T K : InManifold C o} (hd : Disjoint T.support K.support) :
    ∃ G : InManifold C o, G.figure = T.figure ⊔ K.figure := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨K, by rw [InManifold.void_figure]; exact (bot_sup_eq _).symm⟩
  obtain rfl | ⟨Q, rfl⟩ := K.eq_void_or_exists_graph_eq
  · exact ⟨P.graph, by rw [InManifold.void_figure o]; exact (sup_bot_eq _).symm⟩
  rw [InManifold.Drawing.support_graph, InManifold.Drawing.support_graph] at hd
  have hS := P.diagram.isLoose_shape
  have hS' := Q.diagram.isLoose_shape
  obtain ⟨χ, N'', Θ, Θ', hχ, h, h', hr⟩ := exists_chart_pair (isSpaceChart_drawing P)
    (isSpaceChart_drawing Q) (isCompact_shapePoints hS) P.support_subset_nhd
    (isCompact_shapePoints hS') Q.support_subset_nhd hd
  have hU : (unionShape (P.diagram.shape.move Θ) (Q.diagram.shape.move Θ')).IsLoose :=
    isLoose_unionShape (hS.move h.contDiff h.injective h.det3_pos)
      (hS'.move h'.contDiff h'.injective h'.det3_pos) (by
        rw [shapePoints_move, shapePoints_move]
        exact hr.mono (image_subset_range _ _) (image_subset_range _ _))
  obtain ⟨G, hG⟩ := exists_looseGraph hχ hU (by
    rw [shapePoints_unionShape, shapePoints_move, shapePoints_move]
    exact union_subset (image_subset_iff.2 h.mem) (image_subset_iff.2 h'.mem))
  refine ⟨G, ?_⟩
  rw [hG, shapeFigure_unionShape, Figure.image_sup, h.image_shapeFigure hχ hS Subset.rfl,
    h'.image_shapeFigure hχ hS' Subset.rfl, figure_graph_drawing, figure_graph_drawing]

open Classical in
/-- **The union of two ribbon graphs without common points**; when they have common points it is
the first of them. -/
def unionGraph [T2Space M] (T K : InManifold C o) : InManifold C o :=
  if h : Disjoint T.support K.support then (exists_union h).choose else T

/-- The figure of the union is the union of the figures. -/
theorem figure_unionGraph [T2Space M] {T K : InManifold C o}
    (hd : Disjoint T.support K.support) : (unionGraph T K).figure = T.figure ⊔ K.figure := by
  rw [unionGraph, dif_pos hd]
  exact (exists_union hd).choose_spec

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] in
/-- The points of a union of figures are the points of the two. -/
theorem points_sup (F G : ManifoldFigure C I M) :
    ManifoldFigure.points (F ⊔ G) = ManifoldFigure.points F ∪ ManifoldFigure.points G := by
  simp only [ManifoldFigure.points, Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union,
    biUnion_union]
  exact union_union_union_comm _ _ _ _

/-- The points of the union are the points of the two graphs. -/
theorem support_unionGraph [T2Space M] {T K : InManifold C o}
    (hd : Disjoint T.support K.support) :
    (unionGraph T K).support = T.support ∪ K.support := by
  rw [support_eq_points, figure_unionGraph hd, points_sup, ← support_eq_points,
    ← support_eq_points]

/-- A family moved by one map of space. -/
def moveFamily (F : LooseFamily C) {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hinj : Function.Injective Θ) (hdet : ∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0))
      (fderiv ℝ Θ x (0, 1, 0)) (fderiv ℝ Θ x (0, 0, 1))) : LooseFamily C where
  graph := F.graph
  colouring := F.colouring
  strand r p := Θ (F.strand r p)
  framing r p := fderiv ℝ Θ (F.strand r p) (F.framing r p)
  plaque c p := Θ (F.plaque c p)
  strand_contDiff r := hΘ.comp (F.strand_contDiff r)
  framing_contDiff r :=
    ((hΘ.fderiv_right (m := ∞) (by simp)).comp (F.strand_contDiff r)).clm_apply
      (F.framing_contDiff r)
  plaque_contDiff c := hΘ.comp (F.plaque_contDiff c)
  isLoose t ht := (F.isLoose t ht).move hΘ hinj hdet

/-- **A loose move off a graph, united with it**, is a loose move. -/
theorem IsLooseMove.unionGraph [T2Space M] {U : Set M} {T T' K : InManifold C o}
    (h : IsLooseMove U T T') (hK : Disjoint U K.support) :
    IsLooseMove (U ∪ K.support) (Skein.unionGraph T K) (Skein.unionGraph T' K) := by
  have hd : Disjoint T.support K.support := hK.mono_left h.support_subset.1
  have hd' : Disjoint T'.support K.support := hK.mono_left h.support_subset.2
  obtain ⟨ψ, N, F, hψ, hF, h0, h1⟩ := h
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain rfl | ⟨Q, rfl⟩ := K.eq_void_or_exists_graph_eq
  · refine ⟨ψ, N, F, hψ, fun t ht => ⟨(hF t ht).1, (hF t ht).2.trans subset_union_left⟩, ?_, ?_⟩
    · rw [figure_unionGraph hd, InManifold.void_figure o, ← h0]
      exact sup_bot_eq _
    · rw [figure_unionGraph hd', InManifold.void_figure o, ← h1]
      exact sup_bot_eq _
  have hQ := Q.diagram.isLoose_shape
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆
      ⋃ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) := fun t ht =>
    subset_biUnion_of_mem (u := fun t => shapePoints (F.shapeAt t)) ht
  have himage : Disjoint (ψ '' ⋃ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t))
      (Q.chart '' Q.diagram.support) := by
    rw [InManifold.Drawing.support_graph] at hK
    refine hK.mono_left ?_
    rw [image_iUnion₂]
    exact iUnion₂_subset fun t ht => (hF t ht).2
  obtain ⟨χ, N'', Θ, Θ', hχ, g, g', hr⟩ := exists_chart_pair hψ (isSpaceChart_drawing Q)
    (isCompact_stages F) (iUnion₂_subset fun t ht => (hF t ht).1)
    (isCompact_shapePoints hQ) Q.support_subset_nhd himage
  let F₁ := moveFamily F g.contDiff g.injective g.det3_pos
  have hF₁ : ∀ t, F₁.shapeAt t = (F.shapeAt t).move Θ := fun t => by
    simp only [F₁, moveFamily, LooseFamily.shapeAt, Shape.move]
  have hQ' := hQ.move g'.contDiff g'.injective g'.det3_pos
  let G := unionFamily F₁ hQ' fun t _ => by
    rw [hF₁, shapePoints_move, shapePoints_move]
    exact hr.mono (image_subset_range _ _) (image_subset_range _ _)
  have hfig : ∀ t ∈ Icc (0 : ℝ) 1, Figure.image I χ (shapeFigure (G.shapeAt t)) =
      Figure.image I ψ (shapeFigure (F.shapeAt t)) ⊔ Q.graph.figure := fun t ht => by
    rw [shapeAt_unionFamily, shapeFigure_unionShape, Figure.image_sup, hF₁,
      g.image_shapeFigure hχ (S := F.shapeAt t) (F.isLoose t ht) (hsub t ht),
      g'.image_shapeFigure hχ hQ Subset.rfl, figure_graph_drawing]
  refine ⟨χ, N'', G, hχ, fun t ht => ?_, ?_, ?_⟩
  · rw [shapeAt_unionFamily, hF₁, shapePoints_unionShape, shapePoints_move, shapePoints_move,
      image_union, image_image, image_image]
    refine ⟨union_subset (image_subset_iff.2 fun p hp => g.mem p (hsub t ht hp))
      (image_subset_iff.2 g'.mem), union_subset_union ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      change (χ ∘ Θ) p ∈ U
      rw [(g.eventuallyEq p (hsub t ht hp)).self_of_nhds]
      exact (hF t ht).2 (mem_image_of_mem ψ hp)
    · rintro _ ⟨p, hp, rfl⟩
      rw [InManifold.Drawing.support_graph]
      exact ⟨p, hp, (g'.eventuallyEq p hp).self_of_nhds.symm⟩
  · rw [figure_unionGraph hd, hfig 0 hzero, h0]
  · rw [figure_unionGraph hd', hfig 1 hone, h1]

section Invariant

variable [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {X : Type*} [AddCommGroup X] [Module k X]
  {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  [IsManifold I ∞ M] in
/-- The part of a union with a figure that misses the set. -/
theorem part_sup_of_disjoint (F G : ManifoldFigure C I M) {S : Set M}
    (hG : Disjoint (ManifoldFigure.points G) S) : (F ⊔ G).part S = F.part S := by
  refine Prod.ext (Subset.antisymm ?_ fun z hz => ⟨Or.inl hz.1, hz.2⟩)
    (Subset.antisymm ?_ fun w hw => ⟨Or.inl hw.1, hw.2⟩)
  · rintro z ⟨hz | hz, hS⟩
    · exact ⟨hz, hS⟩
    · exact absurd hS (disjoint_left.1 hG (Or.inl ⟨z, hz, rfl⟩))
  · rintro w ⟨hw | hw, x, hx, hS⟩
    · exact ⟨hw, x, hx, hS⟩
    · exact absurd hS (disjoint_left.1 hG (Or.inr (mem_iUnion₂.2 ⟨w, hw, hx⟩)))

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  [IsManifold I ∞ M] in
/-- The part of a union is the union of the parts. -/
theorem part_sup_eq (F G : ManifoldFigure C I M) (S : Set M) :
    (F ⊔ G).part S = F.part S ⊔ G.part S :=
  Prod.ext (ext fun _ => or_and_right) (ext fun _ => or_and_right)

/-- An instance of the skein relation off a graph, united with it, is an instance. -/
theorem isRelationInstance_unionGraph [T2Space M] {K : InManifold C o} {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold C o} {β : ℝ × ℝ × ℝ → M}
    {A B : FreeMonoidalCategory (C × Bool)} {D : Fin n → RibbonDiagramB C A B}
    (h : IsRelationInstance θ o c T β D) (hT : ∀ i, Disjoint (T i).support K.support)
    (hβ : Disjoint (β '' Icc 0 1) K.support) :
    IsRelationInstance θ o c (fun i => Skein.unionGraph (T i) K) β D := by
  obtain ⟨hθ, hcube, hout, hin, hsum⟩ := h
  refine ⟨hθ, hcube, fun i j => ?_, fun i => ?_, hsum⟩
  · simp only [figure_unionGraph (hT i), figure_unionGraph (hT j), part_sup_eq, hout i j]
  · simp only [figure_unionGraph (hT i)]
    rw [part_sup_of_disjoint _ _ (support_eq_points K ▸ hβ.symm), hin i]

/-- **The union with a fixed graph turns invariants into invariants.** An invariant on a region
`W` gives, by the union with a graph of `W`, an invariant on every part of `W` off that graph. -/
theorem IsRegionInvariant.comp_unionGraph [T2Space M] {f : InManifold C o → X} {W U : Set M}
    (hf : IsRegionInvariant k θ W f) {K : InManifold C o} (hKW : K.support ⊆ W) (hUW : U ⊆ W)
    (hUK : Disjoint U K.support) :
    IsRegionInvariant k θ U fun T => f (Skein.unionGraph T K) := by
  refine ⟨fun T T' h => hf.map_move _ _ ((h.unionGraph hUK).mono (union_subset hUW hKW)),
    fun n c T β A B D h hT hβ => ?_⟩
  refine hf.map_relation n c _ β A B D
    (isRelationInstance_unionGraph h (fun i => hUK.mono_left (hT i)) (hUK.mono_left hβ))
    (fun i => ?_) (hβ.trans hUW)
  rw [support_unionGraph (hUK.mono_left (hT i))]
  exact union_subset ((hT i).trans hUW) hKW

end Invariant

end LatticeConjectures.Skein
