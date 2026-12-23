/-
The embedding of a ribbon graph in a bordism, continued to the free ends.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# The embedding of a ribbon graph continued to the free ends

A ribbon graph in a bordism is drawn in the cube, and an embedding of a part of the open cube
carries the drawing into the bordism.  This embedding continues to the points of the drawing on the
faces of the cube, which go to the marked points.

## Main definitions

* `FurtherNotions.DualGraph.IsClosedChart`: being the continued embedding.

## Main results

* `FurtherNotions.DualGraph.exists_closedChart`: the embedding continues.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter DGGPR

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- The points of a drawing are limits of those in the open cube. -/
theorem support_subset_closure {A B : Boundary C} (D : Diagram A B) :
    D.support ⊆ closure (D.support ∩ openCube) := by
  rintro x (hx | hx)
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
    rw [← closure_Ioo zero_ne_one] at hs
    refine closure_mono ?_ (image_closure_subset_closure_image (D.strand_contDiff r).continuous
      (mem_image_of_mem _ hs))
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨D.strand_mem_support r (Ioo_subset_Icc_self hu),
      D.strand_mem_openCube r u (Ioo_subset_Icc_self hu) fun e _ he => ?_⟩
    cases e <;> simp [level] at he <;> linarith [hu.1, hu.2]
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact subset_closure ⟨D.plaque_mem_support c hq, D.plaque_mem_openCube c q hq⟩

/-- At a point of the drawing on a face the embedding tends to the marked point. -/
theorem tendsto_chart (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty)
    {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
    (hc : Continuous c) (hinj : Function.Injective c) {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then T.top else T.bottom).pts)
    {p : MarkedPoint C F} {h' : T.nhd.Nonempty}
    (he : IsProductEnd c T.nhd (T.chart h') top a p) :
    Tendsto (T.chart h) (𝓝[T.diagram.support ∩ openCube] (a.1.1, a.1.2, level top))
      (𝓝 (c (Manifold.halfLineMk 0, p.pt))) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun x hx => ?_
  obtain ⟨l, hl, hlx⟩ := mapClusterPt_iff_ultrafilter.1 hx
  exact he.eq_of_tendsto hc hinj T.diagram ha (hl.trans nhdsWithin_le_nhds)
    (hl.trans inf_le_right) hlx

/-- The points of the drawing on a face that go to one marked point are equal. -/
theorem fst_eq_of_isProductEnd (T : CobordismGraph (S := S) (S' := S') W)
    {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool}
    {a a' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p p' : MarkedPoint C F} {h h' : T.nhd.Nonempty}
    (he : IsProductEnd c T.nhd (T.chart h) top a p)
    (he' : IsProductEnd c T.nhd (T.chart h') top a' p') (hp : p.pt = p'.pt) : a.1 = a'.1 := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, hg, -, hq⟩ := he
  obtain ⟨-, -, g', k', U', δ', -, haU', hδ', -, -, -, hg', -, hq'⟩ := he'
  have hu : min δ δ' / 2 ∈ Ioo (0 : ℝ) (min δ δ') :=
    ⟨half_pos (lt_min hδ hδ'), half_lt_self (lt_min hδ hδ')⟩
  obtain ⟨h1, e1⟩ := hq a.1 haU _ ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  obtain ⟨h2, e2⟩ := hq' a'.1 haU' _ ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩
  have e := T.injOn_chart h h1 h2 (by rw [e1, e2, hg, hg', hp])
  simp only [Prod.mk.injEq] at e
  exact Prod.ext e.1 e.2.1

/-- The map `ψ` embeds the drawing of the graph `T`, with its free ends: in the open cube it is the
embedding of the graph, and the points on the bottom and top faces go to the marked points. -/
structure IsClosedChart (T : CobordismGraph (S := S) (S' := S') W) (ψ : ℝ × ℝ × ℝ → W.carrier) :
    Prop where
  eqOn : ∀ h, EqOn ψ (T.chart h) openCube
  continuousOn : ContinuousOn ψ T.diagram.support
  injOn : InjOn ψ T.diagram.support
  bottom_eq : ∀ a ∈ T.bottom.pts, ∀ p h, IsProductEnd W.inCollar T.nhd (T.chart h) false a p →
    ψ (a.1.1, a.1.2, level false) = W.inEnd p.pt
  top_eq : ∀ a ∈ T.top.pts, ∀ p h, IsProductEnd W.outCollar T.nhd (T.chart h) true a p →
    ψ (a.1.1, a.1.2, level true) = W.outEnd p.pt

/-- **The embedding continued to the free ends.** The embedding of a graph in a bordism continues to
an embedding of its whole drawing. -/
theorem exists_closedChart [Nonempty W.carrier] (T : CobordismGraph (S := S) (S' := S') W) :
    ∃ ψ, IsClosedChart T ψ := by
  classical
  set A := T.diagram.support ∩ openCube with hAdef
  have hA : T.diagram.support ⊆ closure A := support_subset_closure T.diagram
  have hface : ∀ top, ∀ a ∈ (if top then T.top else T.bottom).pts,
      (a.1.1, a.1.2, level top) ∈ T.diagram.support := fun top a ha => by
    obtain ⟨b, -, hb⟩ := T.diagram.boundary_covered top a ha
    exact hb ▸ T.diagram.strand_mem_support b.1 (level_mem b.2)
  by_cases h : T.nhd.Nonempty
  swap
  · have hs : T.diagram.support = ∅ := subset_empty_iff.1 (hA.trans (closure_minimal
      (T.support_subset_nhd.trans (not_nonempty_iff_eq_empty.1 h).subset) isClosed_empty))
    rw [hs] at hface
    exact ⟨fun _ => Classical.arbitrary _, fun h' => (h h').elim, by simp [hs], by simp [hs],
      fun a ha => (hface false a ha).elim, fun a ha => (hface true a ha).elim⟩
  have hin : ∀ x ∈ A, Tendsto (T.chart h) (𝓝[A] x) (𝓝 (T.chart h x)) := fun x hx =>
    (T.mdifferentiableAt_chart h (T.support_subset_nhd hx)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hci := W.isLocalDiffeomorph_inCollar.contMDiff.continuous
  have hco := W.isLocalDiffeomorph_outCollar.contMDiff.continuous
  have hbot : ∀ a ∈ T.bottom.pts, ∀ p h', IsProductEnd W.inCollar T.nhd (T.chart h') false a p →
      Tendsto (T.chart h) (𝓝[A] (a.1.1, a.1.2, level false)) (𝓝 (W.inEnd p.pt)) :=
    fun a ha p h' he => tendsto_chart T h hci W.injective_inCollar ha he
  have htop : ∀ a ∈ T.top.pts, ∀ p h', IsProductEnd W.outCollar T.nhd (T.chart h') true a p →
      Tendsto (T.chart h) (𝓝[A] (a.1.1, a.1.2, level true)) (𝓝 (W.outEnd p.pt)) :=
    fun a ha p h' he => tendsto_chart T h hco W.injective_outCollar ha he
  have hlim : ∀ x ∈ T.diagram.support, ∃ y, Tendsto (T.chart h) (𝓝[A] x) (𝓝 y) := by
    intro x hx
    rcases mem_openCube_or_face T.diagram hx with hc | ⟨top, a, ha, rfl⟩
    · exact ⟨_, hin x ⟨hx, hc⟩⟩
    · cases top
      · obtain ⟨p, -, h', he⟩ := T.bottom_end a ha
        exact ⟨_, hbot a ha p h' he⟩
      · obtain ⟨p, -, h', he⟩ := T.top_end a ha
        exact ⟨_, htop a ha p h' he⟩
  set ψ := openCube.piecewise (T.chart h) (extendFrom A (T.chart h)) with hψ
  have heq : EqOn ψ (extendFrom A (T.chart h)) T.diagram.support := fun x hx => by
    by_cases hc : x ∈ openCube
    · rw [hψ, piecewise_eq_of_mem _ _ _ hc]
      exact (extendFrom_eq (hA hx) (hin x ⟨hx, hc⟩)).symm
    · exact piecewise_eq_of_notMem _ _ _ hc
  have hbot' : ∀ a ∈ T.bottom.pts, ∀ p h', IsProductEnd W.inCollar T.nhd (T.chart h') false a p →
      ψ (a.1.1, a.1.2, level false) = W.inEnd p.pt := fun a ha p h' he =>
    (heq (hface false a ha)).trans (extendFrom_eq (hA (hface false a ha)) (hbot a ha p h' he))
  have htop' : ∀ a ∈ T.top.pts, ∀ p h', IsProductEnd W.outCollar T.nhd (T.chart h') true a p →
      ψ (a.1.1, a.1.2, level true) = W.outEnd p.pt := fun a ha p h' he =>
    (heq (hface true a ha)).trans (extendFrom_eq (hA (hface true a ha)) (htop a ha p h' he))
  have hcube : EqOn ψ (T.chart h) openCube := piecewise_eqOn _ _ _
  refine ⟨ψ, fun _ => hcube, (continuousOn_extendFrom hA hlim).congr heq, ?_, hbot', htop'⟩
  have hne : ∀ x ∈ A, ∀ top, ∀ a ∈ (if top then T.top else T.bottom).pts,
      ψ x ≠ ψ (a.1.1, a.1.2, level top) := by
    rintro x hx (_ | _) a ha
    · obtain ⟨p, -, h', he⟩ := T.bottom_end a ha
      rw [hcube hx.2, hbot' a ha p h' he]
      exact T.chart_ne_inEnd h (T.support_subset_nhd hx) p.pt
    · obtain ⟨p, -, h', he⟩ := T.top_end a ha
      rw [hcube hx.2, htop' a ha p h' he]
      exact T.chart_ne_outEnd h (T.support_subset_nhd hx) p.pt
  intro x hx y hy hxy
  rcases mem_openCube_or_face T.diagram hx with hc | ⟨top, a, ha, rfl⟩ <;>
    rcases mem_openCube_or_face T.diagram hy with hc' | ⟨top', a', ha', rfl⟩
  · rw [hcube hc, hcube hc'] at hxy
    exact T.injOn_chart h (T.support_subset_nhd ⟨hx, hc⟩) (T.support_subset_nhd ⟨hy, hc'⟩) hxy
  · exact absurd hxy (hne x ⟨hx, hc⟩ top' a' ha')
  · exact absurd hxy.symm (hne y ⟨hy, hc'⟩ top a ha)
  · cases top <;> cases top'
    · obtain ⟨p, -, h', he⟩ := T.bottom_end a ha
      obtain ⟨p', -, h'', he'⟩ := T.bottom_end a' ha'
      rw [hbot' a ha p h' he, hbot' a' ha' p' h'' he'] at hxy
      rw [fst_eq_of_isProductEnd T he he' (congrArg Prod.snd (W.injective_inCollar hxy))]
    · obtain ⟨p, -, h', he⟩ := T.bottom_end a ha
      obtain ⟨p', -, h'', he'⟩ := T.top_end a' ha'
      rw [hbot' a ha p h' he, htop' a' ha' p' h'' he'] at hxy
      exact (disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, hxy.symm⟩).elim
    · obtain ⟨p, -, h', he⟩ := T.top_end a ha
      obtain ⟨p', -, h'', he'⟩ := T.bottom_end a' ha'
      rw [htop' a ha p h' he, hbot' a' ha' p' h'' he'] at hxy
      exact (disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, hxy⟩).elim
    · obtain ⟨p, -, h', he⟩ := T.top_end a ha
      obtain ⟨p', -, h'', he'⟩ := T.top_end a' ha'
      rw [htop' a ha p h' he, htop' a' ha' p' h'' he'] at hxy
      rw [fst_eq_of_isProductEnd T he he' (congrArg Prod.snd (W.injective_outCollar hxy))]

end FurtherNotions.DualGraph

end
