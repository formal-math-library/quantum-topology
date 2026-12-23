/-
A diagram as a factor of a diagram, and redrawings of a factor.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Beside
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.TraceFollow
import Canon.Lemmas.FurtherProofs.SplitProduct.JointStates

/-!
# Factors and their redrawings

A diagram is a factor of another when its segments and crossings are some of those of the other
and no further segment meets it, as for two diagrams side by side.  When a link and a link with it
as a part are drawn twice, the traces of the whole carry the plain points and the crossings of the
factor as its own traces do.

* `FurtherProofs.SplitProduct.Factor`: factors.
* `FurtherProofs.SplitProduct.Beside.leftFactor`, `Beside.rightFactor`: the two factors.
* `FurtherProofs.SplitProduct.Factor.follows`: plain points of the factor.
* `FurtherProofs.SplitProduct.Factor.renumbering`: **crossings of the factor.**
-/

open Set GlFoam FoamCat
open FloerLinks.TraceMatching
open scoped Manifold

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3

/-- The diagram `D` consists of segments and crossings of `E` that meet no other segment. -/
structure Factor (D E : DrawnDiagram) where
  /-- The segments. -/
  edge : Fin D.numEdges → Fin E.numEdges
  /-- The crossings. -/
  cross : Fin D.numCrossings → Fin E.numCrossings
  /-- They start where they started. -/
  tail_eq : ∀ e, E.tail (edge e) = D.tail e
  /-- They end where they ended. -/
  head_eq : ∀ e, E.head (edge e) = D.head e
  /-- The segments over are kept. -/
  over_eq : ∀ c, E.overEdge (cross c) = edge (D.overEdge c)
  /-- The segments under are kept. -/
  under_eq : ∀ c, E.underEdge (cross c) = edge (D.underEdge c)
  /-- The plain segments are kept. -/
  plain_iff : ∀ e, E.IsPlain (edge e) ↔ D.IsPlain e
  /-- The other segments miss the diagram. -/
  apart : ∀ e ∉ range edge, Disjoint (segment ℝ (E.tail e) (E.head e)) (diagramSupport D)

namespace Factor

variable {D E : DrawnDiagram} (P : Factor D E)

include P

theorem segment_eq (e : Fin D.numEdges) :
    segment ℝ (E.tail (P.edge e)) (E.head (P.edge e)) = segment ℝ (D.tail e) (D.head e) := by
  rw [P.tail_eq, P.head_eq]

theorem support_subset : diagramSupport D ⊆ diagramSupport E :=
  iUnion_subset fun e => P.segment_eq e ▸ subset_iUnion_of_subset (P.edge e) subset_rfl

/-- A segment of the whole through a point of the factor is one of the factor. -/
theorem mem_range_edge {e : Fin E.numEdges} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (E.tail e) (E.head e)) (hD : x ∈ diagramSupport D) :
    e ∈ range P.edge :=
  by_contra fun h => Set.disjoint_left.1 (P.apart e h) hx hD

theorem plainSupport_eq : plainSupport D = plainSupport E ∩ diagramSupport D := by
  refine Subset.antisymm (fun x hx => ?_) fun x ⟨hx, hD⟩ => ?_
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    exact ⟨mem_iUnion₂.2 ⟨P.edge e, (P.plain_iff e).2 he, P.segment_eq e ▸ hxe⟩,
      mem_iUnion.2 ⟨e, hxe⟩⟩
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    obtain ⟨d, rfl⟩ := P.mem_range_edge hxe hD
    exact mem_iUnion₂.2 ⟨d, (P.plain_iff d).1 he, P.segment_eq d ▸ hxe⟩

/-- A crossing of the whole through which a segment of the factor runs is one of the factor. -/
theorem exists_cross {c : Fin E.numCrossings} {d : Fin D.numEdges}
    (h : P.edge d = E.overEdge c) : ∃ a, P.cross a = c ∧ D.overEdge a = d := by
  have hd : ¬ D.IsPlain d := fun hp => ((P.plain_iff d).2 hp c).1 h.symm
  obtain ⟨a, rfl | rfl⟩ := exists_crossing_of_not_isPlain hd
  · rw [← P.over_eq] at h
    exact ⟨a, Sum.inl.inj (E.crossing_injective (a₁ := .inl _) (a₂ := .inl c) h), rfl⟩
  · rw [← P.under_eq] at h
    exact absurd (E.crossing_injective (a₁ := .inr (P.cross a)) (a₂ := .inl c) h) (by simp)

theorem freeSupport_eq : freeSupport D = freeSupport E ∩ diagramSupport D := by
  refine Subset.antisymm (fun x ⟨hx, hfree⟩ => ⟨⟨P.support_subset hx, fun c hc => ?_⟩, hx⟩)
    fun x ⟨⟨_, hfree⟩, hD⟩ => ⟨hD, fun c hc => hfree (P.cross c)
      ⟨by rw [P.over_eq, P.segment_eq]; exact hc.1,
        by rw [P.under_eq, P.segment_eq]; exact hc.2⟩⟩
  obtain ⟨d, hd⟩ := P.mem_range_edge hc.1 hx
  obtain ⟨a, rfl, -⟩ := P.exists_cross hd
  exact hfree a ⟨P.segment_eq _ ▸ P.over_eq a ▸ hc.1, P.segment_eq _ ▸ P.under_eq a ▸ hc.2⟩

/-- A connected set of the whole through a point of the factor lies in the factor. -/
theorem subset_support {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) (hE : S ⊆ diagramSupport E)
    {x : ℝ × ℝ} (hxS : x ∈ S) (hxD : x ∈ diagramSupport D) : S ⊆ diagramSupport D := by
  have hcl : ∀ {ι : Type} [Finite ι] (a b : ι → ℝ × ℝ), IsClosed (⋃ i, segment ℝ (a i) (b i)) :=
    fun a b => isClosed_iUnion_of_finite fun i => by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  let R : Set (ℝ × ℝ) := ⋃ e : {e // e ∉ range P.edge}, segment ℝ (E.tail e.1) (E.head e.1)
  have hcov : S ⊆ diagramSupport D ∪ R := fun y hy => by
    obtain ⟨e, he⟩ := mem_iUnion.1 (hE hy)
    by_cases h : e ∈ range P.edge
    · obtain ⟨d, rfl⟩ := h
      exact .inl (mem_iUnion.2 ⟨d, P.segment_eq d ▸ he⟩)
    · exact .inr (mem_iUnion.2 ⟨⟨e, h⟩, he⟩)
  have hdis : Disjoint (diagramSupport D) R :=
    disjoint_iUnion_right.2 fun e => (P.apart e.1 e.2).symm
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hS (diagramSupport D) R (hcl _ _)
    (hcl _ _) hcov (by rw [hdis.inter_eq, inter_empty])).resolve_right fun h => ?_
  exact Set.disjoint_left.1 hdis hxD (h hxS)

variable {h h₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- Arcs of the whole through a point of the factor are arcs of the factor. -/
theorem joinedIn (hh : EqOn h₂ h (diagramSupport D)) {p : ℝ × ℝ} (hp : p ∈ diagramSupport D)
    {z : ℝ × ℝ} (hj : JoinedIn (h₂ '' freeSupport E) (h p) z) :
    JoinedIn (h '' freeSupport D) (h p) z := by
  obtain ⟨γ, hγ⟩ := hj
  have hS : IsPreconnected (h₂.symm '' range γ) :=
    (isPreconnected_range γ.continuous).image _ h₂.symm.continuous.continuousOn
  have hfree : ∀ t, h₂.symm (γ t) ∈ freeSupport E := fun t => by
    obtain ⟨y, hy, e⟩ := hγ t
    rwa [← e, Homeomorph.symm_apply_apply]
  have hsub : h₂.symm '' range γ ⊆ diagramSupport D := by
    refine P.subset_support hS ?_ ⟨γ 0, mem_range_self _, ?_⟩ hp
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact (hfree t).1
    · rw [γ.source, h₂.symm_apply_eq, hh hp]
  refine ⟨γ, fun t => ?_⟩
  have ht := hsub (mem_image_of_mem _ (mem_range_self t))
  refine ⟨h₂.symm (γ t), P.freeSupport_eq ▸ ⟨hfree t, ht⟩, ?_⟩
  rw [← hh ht, Homeomorph.apply_symm_apply]

section Redraw

variable {D' E' : DrawnDiagram} (P' : Factor D' E') {g g₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {m n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  (hD : Draws D L h) (hD' : Draws D' L g)
  (hh : EqOn h₂ h (diagramSupport D)) (hg : EqOn g₂ g (diagramSupport D'))
  {ρ Ω : PlaneIsotopy} (hρ : Follows D h g ρ) (hΩ : Follows E h₂ g₂ Ω)
  (hΩp : Ω.toFun 1 '' plainSupport E = plainSupport E')

include P' hD hD' hh hg hρ hΩ hΩp

/-- **Plain points of the factor** go to plain points of the factor on the same arcs. -/
theorem follows {x : ℝ × ℝ} (hx : x ∈ plainSupport D) :
    Ω.toFun 1 x ∈ plainSupport D' ∧
      JoinedIn (freeSupport D') (ρ.toFun 1 x) (Ω.toFun 1 x) := by
  have hxD : x ∈ diagramSupport D := (mem_freeSupport_of_plain hx).1
  have hxE : x ∈ plainSupport E := (P.plainSupport_eq ▸ hx).1
  have hj : JoinedIn (h '' freeSupport D) (h x) (g₂ (Ω.toFun 1 x)) :=
    P.joinedIn hh hxD (by simpa only [hh hxD] using hΩ x hxE)
  obtain ⟨y, hy, hye⟩ := (image_freeSupport_of_draws hD hD').subset hj.target_mem
  have hy' : y = Ω.toFun 1 x := g₂.injective ((hg hy.1).trans hye)
  subst hy'
  refine ⟨P'.plainSupport_eq ▸ ⟨hΩp.subset ⟨x, hxE, rfl⟩, hy.1⟩, ?_⟩
  rw [hg hy.1] at hj
  obtain ⟨γ, hγ⟩ := (hρ x hx).symm.trans hj
  refine ⟨(γ.map g.symm.continuous).cast (g.symm_apply_apply _).symm
    (g.symm_apply_apply _).symm, fun t => ?_⟩
  obtain ⟨z, hz, hzt⟩ := (image_freeSupport_of_draws hD hD').subset (hγ t)
  show g.symm (γ t) ∈ freeSupport D'
  rwa [← hzt, Homeomorph.symm_apply_apply]

/-- **Crossings of the factor** are renumbered as by its own traces. -/
theorem renumbering {N : ℕ} (hD₀ : CrossingsApart D) (hD₁ : CrossingsApart D')
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {F : GradedChainMap N D D' 0}
    (hF : IsTraceMap ρ σ F) {τ : Fin E.numCrossings ≃ Fin E'.numCrossings}
    {G : GradedChainMap N E E' 0} (hG : IsTraceMap Ω τ G) (c : Fin D.numCrossings) :
    τ (P.cross c) = P'.cross (σ c) := by
  obtain ⟨hmem, hj⟩ := follows P P' hD hD' hh hg hρ hΩ hΩp
    (tail_head_mem_plainSupport hD₀ (c := c) (.inl rfl)).1
  have e := (hG.corner (P.cross c)).1
  rw [P.over_eq, P.tail_eq] at e
  rw [e] at hmem hj
  rw [(hF.corner c).1] at hj
  obtain ⟨d, hd⟩ := P'.mem_range_edge (left_mem_segment ℝ _ _) (mem_freeSupport_of_plain hmem).1
  obtain ⟨a, ha, hda⟩ := P'.exists_cross hd
  rw [← hd, P'.tail_eq, ← hda] at hj
  have := Sum.inl.inj (D'.crossing_injective (a₁ := .inl (σ c)) (a₂ := .inl a)
    (eq_of_joinedIn_tail hD₁ (not_isPlain (.inl rfl)) (not_isPlain (.inl rfl)) hj))
  rw [this, ha]

end Redraw

end Factor

namespace Beside

variable {D D' D'' : DrawnDiagram} (B : Beside D D' D'')

include B in
private theorem support_half (e : Fin D.numEdges) (e' : Fin D'.numEdges) :
    Disjoint (segment ℝ (D'.tail e') (D'.head e')) (segment ℝ (D.tail e) (D.head e)) :=
  Set.disjoint_left.2 fun p hp' hp => by
    have h1 : p.1 < 0 := (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).segment_subset
      (B.left e).1 (B.left e).2 hp
    have h2 : 0 < p.1 := (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).segment_subset
      (B.right e').1 (B.right e').2 hp'
    exact lt_asymm h1 h2

/-- The first diagram is a factor of the whole. -/
def leftFactor : Factor D D'' where
  edge e := B.edge (.inl e)
  cross c := B.cross (.inl c)
  tail_eq _ := B.tail_eq _
  head_eq _ := B.head_eq _
  over_eq _ := B.over_eq _
  under_eq _ := B.under_eq _
  plain_iff _ := B.isPlain_iff _
  apart e he := by
    obtain ⟨y | y, rfl⟩ := B.edge.surjective e
    · exact absurd ⟨y, rfl⟩ he
    · rw [B.tail_eq, B.head_eq]
      exact disjoint_iUnion_right.2 fun a => B.support_half a y

/-- The second diagram is a factor of the whole. -/
def rightFactor : Factor D' D'' where
  edge e := B.edge (.inr e)
  cross c := B.cross (.inr c)
  tail_eq _ := B.tail_eq _
  head_eq _ := B.head_eq _
  over_eq _ := B.over_eq _
  under_eq _ := B.under_eq _
  plain_iff _ := B.isPlain_iff _
  apart e he := by
    obtain ⟨y | y, rfl⟩ := B.edge.surjective e
    · rw [B.tail_eq, B.head_eq]
      exact disjoint_iUnion_right.2 fun a => (B.support_half y a).symm
    · exact absurd ⟨y, rfl⟩ he

end Beside

end FurtherProofs.SplitProduct
