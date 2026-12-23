/-
Decorated cobordisms without their ribbons of trivial colour.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.ErasedFigure
import Canon.Lemmas.FurtherNotions.KirbyValue.ErasedRibbons

/-!
# Decorated cobordisms without their ribbons of trivial colour

In a strict category in which the unit has no factors the marked points of a decorated surface
whose colour is the unit can be left out, together with the ribbons and coupons of trivial colour
of the decorated cobordisms.  This is compatible with gluing: where a ribbon of the composite
crosses the seam, it has the colour of the marked point there.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.eraseSurface`: a surface without its trivial marked points.
* `FurtherTheorems.GeneralisedOrbifolds.eraseGraph`, `eraseCobordism`: graphs and cobordisms without
  their trivial parts.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.figure_eraseGraph`: the figure that is left.
* `FurtherTheorems.GeneralisedOrbifolds.isGluing_erase`: erasing is compatible with gluing.
-/

open BordismB CategoryTheory DGGPR Filter Manifold MonoidalCategory RibbonGraphB Set
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyValue (HasPrimeUnit erased erasedFigure figure_erased)
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- A decorated surface without its marked points of trivial colour. -/
abbrev eraseSurface (S : DecoratedSurface V) (A : Set (MarkedPoint V S.surface))
    (hA : A = {p ∈ S.marks | p.colour ≠ 𝟙_ V}) : DecoratedSurface V where
  toExtendedSurface := S.toExtendedSurface
  marks := A
  finite_marks := hA ▸ S.finite_marks.subset (sep_subset _ _)
  injOn_pt := hA ▸ S.injOn_pt.mono (sep_subset _ _)

/-- The points of a face of the cube whose colour is not trivial. -/
def eraseBoundary (B : Boundary V) : Boundary V where
  pts := {a ∈ B.pts | a.2.2.1 ≠ 𝟙_ V}
  finite := B.finite.subset (sep_subset _ _)
  mem_openSquare a ha := B.mem_openSquare a ha.1
  framing_ne_zero a ha := B.framing_ne_zero a ha.1
  position_injective a ha b hb := B.position_injective a ha.1 b hb.1

variable [RightRigidCategory V]

section Colour

variable {S S' S'' : DecoratedSurface V}

/-- The points of one colour of a graph tend only to points of this colour inside the bordism. -/
theorem colour_eq_of_mem_closure {W : BordismB S.surface S'.surface}
    (G : CobordismGraph (S := S) (S' := S') W) {c : V}
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V}
    (hz : z ∈ G.figure.1)
    (h : z.1 ∈ closure (Sigma.fst '' {z ∈ G.figure.1 | z.2.2.2 = c})) : z.2.2.2 = c := by
  obtain ⟨hn, w, ⟨ρ, s, hs, a, -, b, -, e, rfl⟩, hcube, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
  have hN : ∀ r t, t ∈ Icc (0 : ℝ) 1 → G.diagram.strand r t ∈ openCube →
      G.diagram.strand r t ∈ G.nhd := fun r t ht hc =>
    G.support_subset_nhd ⟨G.diagram.strand_mem_support r ht, hc⟩
  set K : Set (ℝ × ℝ × ℝ) := ⋃ r ∈ {r | G.diagram.colouring.ribbon r = c},
    G.diagram.strand r '' Icc 0 1 with hK
  have hKc : IsClosed K := (toFinite _).isClosed_biUnion fun r _ =>
    (isCompact_Icc.image (G.diagram.strand_contDiff r).continuous).isClosed
  have hqK : G.diagram.strand ρ s ∈ K := by
    refine hKc.mem_of_frequently_of_tendsto ?_ tendsto_id
    have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (G.chart hn) G.nhd := by
      rintro ⟨x, hx⟩
      exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (eventually_of_mem (G.isOpen_nhd.mem_nhds hx)
          fun y hy => (G.contMDiffOn_chart hn).contMDiffAt (G.isOpen_nhd.mem_nhds hy))
        (G.bijective_mfderiv_chart hn hx)
    have h1 := mem_closure_iff_frequently.1 h
    rw [show (pushPoint (G.chart hn) _).1 = G.chart hn (G.diagram.strand ρ s) from rfl,
      ← hloc.isLocalHomeomorphOn.map_nhds_eq (hN ρ s hs hcube)] at h1
    refine ((frequently_map.1 h1).and_eventually (G.isOpen_nhd.mem_nhds (hN ρ s hs hcube))).mono ?_
    rintro y ⟨⟨z', ⟨hz', hc⟩, he⟩, hy⟩
    obtain ⟨_, w', ⟨ρ', s', hs', a', -, b', -, e', rfl⟩, hcube', rfl⟩ :=
      (G.mem_figure_fst_iff z').1 hz'
    exact mem_biUnion (show ρ' ∈ {r | G.diagram.colouring.ribbon r = c} from hc)
      ⟨s', hs', G.injOn_chart hn (hN ρ' s' hs' hcube') hy he⟩
  obtain ⟨r, hr, s', hs', he⟩ := mem_iUnion₂.1 hqK
  obtain ⟨rfl, -⟩ := G.diagram.strand_injective r ρ s' s hs' hs he
  exact hr

variable {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
  {X : BordismB S.surface S''.surface} {j₁ : M₁.toBordismB.carrier → X.carrier}

/-- A marked point on the outgoing end is a limit of points of the graph with its colour. -/
theorem mem_closure_seam (hj : Continuous j₁) {p : MarkedPoint V S'.surface} (hp : p ∈ S'.marks) :
    j₁ (M₁.toBordismB.outEnd p.pt) ∈
      closure (Sigma.fst '' {z ∈ (M₁.graph.figure.map j₁).1 | z.2.2.2 = p.colour}) := by
  obtain ⟨ε, hε, -, h, -⟩ := M₁.graph.exists_isStraightBelow_outCollar
  have hlim : Tendsto (fun u => j₁ (M₁.toBordismB.outCollar (halfLineMk u, p.pt))) (𝓝[>] 0)
      (𝓝 (j₁ (M₁.toBordismB.outEnd p.pt))) :=
    ((hj.comp (M₁.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const))).tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hε) fun u hu => ?_)
  have hz := (h.ge (mem_ribbonsOver_iff.2 ⟨p, hp, -outward true * u,
    show -outward true * (-outward true * u) ∈ Ioo 0 ε by rwa [DGGPR.outward_mul_self],
    ⟨1, one_pos, 1, one_pos, 0, rfl⟩⟩)).1
  refine ⟨_, ⟨⟨_, hz, rfl⟩, rfl⟩, ?_⟩
  simp only [collarLine, DGGPR.outward_mul_self]

end Colour

variable [IsStrict V] [HasPrimeUnit V] {S S' S'' : DecoratedSurface V}
  {A : Set (MarkedPoint V S.surface)} {A' : Set (MarkedPoint V S'.surface)}
  {A'' : Set (MarkedPoint V S''.surface)}
  (hA : A = {p ∈ S.marks | p.colour ≠ 𝟙_ V}) (hA' : A' = {p ∈ S'.marks | p.colour ≠ 𝟙_ V})
  (hA'' : A'' = {p ∈ S''.marks | p.colour ≠ 𝟙_ V})

/-- A graph in a bordism without its ribbons of trivial colour. -/
def eraseGraph {W : BordismB S.surface S'.surface} (G : CobordismGraph (S := S) (S' := S') W) :
    CobordismGraph (S := eraseSurface S A hA) (S' := eraseSurface S' A' hA') W where
  bottom := eraseBoundary G.bottom
  top := eraseBoundary G.top
  diagram := erased rfl rfl G.diagram
  nhd := G.nhd
  chart := G.chart
  isOpen_nhd := G.isOpen_nhd
  support_subset_nhd := by
    rintro p ⟨hp, hc⟩
    refine G.support_subset_nhd ⟨?_, hc⟩
    rcases hp with hp | hp
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
      exact Or.inl (mem_iUnion.2 ⟨_, s, hs, rfl⟩)
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨_, q, hq, rfl⟩)
  contMDiffOn_chart := G.contMDiffOn_chart
  injOn_chart := G.injOn_chart
  preservesAt_chart := G.preservesAt_chart
  bottom_end a ha := by
    obtain ⟨p, hp, h, he⟩ := G.bottom_end a ha.1
    exact ⟨p, hA.ge ⟨hp, he.1 ▸ ha.2⟩, h, he⟩
  marks_bottom p hp := by
    obtain ⟨a, ha, h, he⟩ := G.marks_bottom p (hA.le hp).1
    exact ⟨a, ⟨ha, he.1.trans_ne (hA.le hp).2⟩, h, he⟩
  top_end a ha := by
    obtain ⟨p, hp, h, he⟩ := G.top_end a ha.1
    exact ⟨p, hA'.ge ⟨hp, he.1 ▸ ha.2⟩, h, he⟩
  marks_top p hp := by
    obtain ⟨a, ha, h, he⟩ := G.marks_top p (hA'.le hp).1
    exact ⟨a, ⟨ha, he.1.trans_ne (hA'.le hp).2⟩, h, he⟩

/-- The figure that is left. -/
theorem figure_eraseGraph {W : BordismB S.surface S'.surface}
    (G : CobordismGraph (S := S) (S' := S') W) :
    (eraseGraph hA hA' G).figure = eraseFigure G.figure := by
  have e : (eraseGraph hA hA' G).diagram.figure = erasedFigure G.diagram.figure :=
    figure_erased rfl rfl G.diagram
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · rw [CobordismGraph.mem_figure_fst_iff, e]
    constructor
    · rintro ⟨h, w, ⟨hw, hc⟩, hcube, rfl⟩
      exact ⟨(G.mem_figure_fst_iff _).2 ⟨h, w, hw, hcube, rfl⟩, hc⟩
    · rintro ⟨hz, hc⟩
      obtain ⟨h, w, hw, hcube, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
      exact ⟨h, w, ⟨hw, hc⟩, hcube, rfl⟩
  · rw [CobordismGraph.mem_figure_snd_iff, e]
    constructor
    · rintro ⟨h, w₀, ⟨hw, hc⟩, he, hs⟩
      exact ⟨(G.mem_figure_snd_iff _).2 ⟨h, w₀, hw, he, hs⟩, he ▸ hc⟩
    · rintro ⟨hw, hc⟩
      obtain ⟨h, w₀, hw₀, he, hs⟩ := (G.mem_figure_snd_iff w).1 hw
      exact ⟨h, w₀, ⟨hw₀, he ▸ hc⟩, he, hs⟩

/-- A decorated cobordism without its ribbons of trivial colour. -/
def eraseCobordism (M : DecoratedCobordism S S') :
    DecoratedCobordism (eraseSurface S A hA) (eraseSurface S' A' hA') :=
  ⟨M.toBordismB, eraseGraph hA hA' M.graph, M.weight⟩

/-- The points of the graph that is left. -/
theorem mem_support_eraseGraph {W : BordismB S.surface S'.surface}
    (G : CobordismGraph (S := S) (S' := S') W) {x : W.carrier} :
    x ∈ (eraseGraph hA hA' G).support ↔
      ((∃ z ∈ G.figure.1, z.2.2.2 ≠ 𝟙_ V ∧ z.1 = x) ∨
        ∃ w ∈ G.figure.2, w.2 ≠ Arrow.mk (𝟙 (𝟙_ V)) ∧ x ∈ range w.1) ∨
      (∃ p ∈ S.marks, p.colour ≠ 𝟙_ V ∧ W.inEnd p.pt = x) ∨
        ∃ p ∈ S'.marks, p.colour ≠ 𝟙_ V ∧ W.outEnd p.pt = x := by
  rw [CobordismGraph.support, CobordismGraph.iUnion_chart_image_support_eq, figure_eraseGraph,
    union_assoc]
  subst hA hA'
  simp only [eraseFigure, image_image, mem_union, mem_image, mem_iUnion, mem_ofPred_eq,
    exists_prop, and_assoc]

/-- **Erasing is compatible with gluing.** -/
theorem isGluing_erase {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    (eraseCobordism hA hA' M₁).IsGluing (eraseCobordism hA' hA'' M₂)
      (eraseCobordism hA hA'' X) := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, hw⟩ := h
  have e₁ : (eraseGraph hA hA' M₁.graph).figure.map j₁ = eraseFigure (M₁.graph.figure.map j₁) := by
    rw [figure_eraseGraph, eraseFigure_map]
  have e₂ : (eraseGraph hA' hA'' M₂.graph).figure.map j₂ =
      eraseFigure (M₂.graph.figure.map j₂) := by
    rw [figure_eraseGraph, eraseFigure_map]
  have hX {x : X.toBordismB.carrier} := mem_support_eraseGraph hA hA'' X.graph (x := x)
  have hseam : ∀ p ∈ S'.marks, p.colour ≠ 𝟙_ V →
      j₁ (M₁.toBordismB.outEnd p.pt) ∈ (eraseGraph hA hA'' X.graph).support := fun p hp hc => by
    refine (eraseGraph hA hA'' X.graph).isClosed_support.closure_subset_iff.2 ?_
      (mem_closure_seam hg.continuous_left hp)
    rintro _ ⟨z, ⟨hz, he⟩, rfl⟩
    exact hX.2 (Or.inl (Or.inl ⟨z, (hfig₁.ge (Or.inl hz)).1, he.trans_ne hc, rfl⟩))
  refine ⟨j₁, j₂, hg, ?_, ?_, ?_, hw⟩
  · refine Subset.antisymm (fun x hx => ?_) ?_
    · rcases hX.1 hx with
        (⟨z, hz, hc, rfl⟩ | ⟨w, hw, hc, q, rfl⟩) | ⟨p, hp, hc, rfl⟩ | ⟨p, hp, hc, rfl⟩
      · by_cases hs : z.1 ∈ range (j₁ ∘ M₁.toBordismB.outEnd)
        · obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ :=
            DecoratedCobordism.fst_mem_of_mem_range_seam hg X.graph hsupp hz hs
          refine Or.inl ⟨_, (mem_support_eraseGraph hA hA' M₁.graph).2
            (Or.inr (Or.inr ⟨p, hp, fun h => hc (Eq.trans ?_ h), rfl⟩)), he⟩
          refine colour_eq_of_mem_closure X.graph hz (he ▸ closure_mono (image_mono ?_)
            (mem_closure_seam hg.continuous_left hp))
          exact fun z hz => ⟨(hfig₁.ge (Or.inl hz.1)).1, hz.2⟩
        · rcases hfig₁.le ⟨hz, hs⟩ with ⟨z, hz', rfl⟩ | ⟨z, hz', rfl⟩
          · exact Or.inl ⟨_, (mem_support_eraseGraph hA hA' M₁.graph).2
              (Or.inl (Or.inl ⟨z, hz', hc, rfl⟩)), rfl⟩
          · exact Or.inr ⟨_, (mem_support_eraseGraph hA' hA'' M₂.graph).2
              (Or.inl (Or.inl ⟨z, hz', hc, rfl⟩)), rfl⟩
      · rcases hfig₂.le hw with ⟨w, hw', rfl⟩ | ⟨w, hw', rfl⟩
        · exact Or.inl ⟨_, (mem_support_eraseGraph hA hA' M₁.graph).2
            (Or.inl (Or.inr ⟨w, hw', hc, q, rfl⟩)), rfl⟩
        · exact Or.inr ⟨_, (mem_support_eraseGraph hA' hA'' M₂.graph).2
            (Or.inl (Or.inr ⟨w, hw', hc, q, rfl⟩)), rfl⟩
      · exact Or.inl ⟨_, (mem_support_eraseGraph hA hA' M₁.graph).2
          (Or.inr (Or.inl ⟨p, hp, hc, rfl⟩)), hg.inCollar_zero _⟩
      · exact Or.inr ⟨_, (mem_support_eraseGraph hA' hA'' M₂.graph).2
          (Or.inr (Or.inr ⟨p, hp, hc, rfl⟩)), hg.outCollar_zero _⟩
    · rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · rcases (mem_support_eraseGraph hA hA' M₁.graph).1 hy with
          (⟨z, hz, hc, rfl⟩ | ⟨w, hw, hc, q, rfl⟩) | ⟨p, hp, hc, rfl⟩ | ⟨p, hp, hc, rfl⟩
        · exact hX.2 (Or.inl (Or.inl ⟨_, (hfig₁.ge (Or.inl ⟨z, hz, rfl⟩)).1, hc, rfl⟩))
        · exact hX.2 (Or.inl (Or.inr ⟨_, hfig₂.ge (Or.inl ⟨w, hw, rfl⟩), hc, q, rfl⟩))
        · exact hX.2 (Or.inr (Or.inl ⟨p, hp, hc, (hg.inCollar_zero _).symm⟩))
        · exact hseam p hp hc
      · rcases (mem_support_eraseGraph hA' hA'' M₂.graph).1 hy with
          (⟨z, hz, hc, rfl⟩ | ⟨w, hw, hc, q, rfl⟩) | ⟨p, hp, hc, rfl⟩ | ⟨p, hp, hc, rfl⟩
        · exact hX.2 (Or.inl (Or.inl ⟨_, (hfig₁.ge (Or.inr ⟨z, hz, rfl⟩)).1, hc, rfl⟩))
        · exact hX.2 (Or.inl (Or.inr ⟨_, hfig₂.ge (Or.inr ⟨w, hw, rfl⟩), hc, q, rfl⟩))
        · exact hg.seam p.pt ▸ hseam p hp hc
        · exact hX.2 (Or.inr (Or.inr ⟨p, hp, hc, (hg.outCollar_zero _).symm⟩))
  · change {z ∈ (eraseGraph hA hA'' X.graph).figure.1 | _} =
      ((eraseGraph hA hA' M₁.graph).figure.map j₁).1 ∪
        ((eraseGraph hA' hA'' M₂.graph).figure.map j₂).1
    rw [e₁, e₂, figure_eraseGraph]
    refine Eq.trans (Set.ext fun z => ?_)
      ((congrArg (fun F => {z ∈ F | z.2.2.2 ≠ 𝟙_ V}) hfig₁).trans (sep_union ..))
    exact and_right_comm
  · change (eraseGraph hA hA'' X.graph).figure.2 =
      ((eraseGraph hA hA' M₁.graph).figure.map j₁).2 ∪
        ((eraseGraph hA' hA'' M₂.graph).figure.map j₂).2
    rw [e₁, e₂, figure_eraseGraph]
    exact (congrArg (fun F => {w ∈ F | w.2 ≠ Arrow.mk (𝟙 (𝟙_ V))}) hfig₂).trans
      (sep_union ..)

end FurtherTheorems.GeneralisedOrbifolds

end
