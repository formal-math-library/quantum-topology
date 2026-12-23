/-
Traces of a whole over the resolutions of a factor.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Factor
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.TraceSplit

/-!
# Traces over a factor

When a link and a link with it as a part are drawn twice, the isotopy of the whole carries every
resolution of the factor into the resolution of the redrawn factor and differs there from the
isotopy of the factor by a map that respects the resolution, so the two traces have one map.

* `FurtherProofs.SplitProduct.exists_connected_plain`: resolutions lead to plain points.
* `FurtherProofs.SplitProduct.IsRedrawn.image_subset`: resolutions of the factor are followed.
* `FurtherProofs.SplitProduct.IsRedrawn.foamMap_eq`: **the two traces have one map.**
-/

open Set GlFoam FoamCat
open FloerLinks.TraceMatching
open scoped Manifold

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Every point of a resolution leads to a plain point inside it. -/
theorem exists_connected_plain {D : DrawnDiagram} {r : D.State} (hD : CrossingsApart D)
    (hu : D.IsUncoloured) {p : ℝ × ℝ} (hp : p ∈ webSupport (D.resolution r)) :
    ∃ S, IsPreconnected S ∧ S ⊆ webSupport (D.resolution r) ∧ p ∈ S ∧
      (S ∩ plainSupport D).Nonempty := by
  have hladder : ∀ c, (r c : ℕ) = 1 → p ∈ ladder D r c → ∃ S, IsPreconnected S ∧
      S ⊆ webSupport (D.resolution r) ∧ p ∈ S ∧ (S ∩ plainSupport D).Nonempty := fun c hc hpc =>
    ⟨_, isPreconnected_ladder hu hc, fun z hz => mem_webSupport_resolution_iff.2 (.inr ⟨c, hz⟩),
      hpc, D.node c 0, rail_subset_ladder ((present_iff hu hc).2 (by decide : (0 : Fin 8) ≠ 3))
        (node_mem_rail c (.inl (by decide))), node_mem_plainSupport hD (by decide)⟩
  by_cases hv : (D.resolution r).IsVertex p
  · obtain ⟨c, hc, rfl | rfl⟩ := exists_node_of_isVertex hu hv
    · exact hladder c hc (rail_subset_ladder ((present_iff hu hc).2 (by decide : (0 : Fin 8) ≠ 3))
        (node_mem_rail c (.inr (by decide))))
    · exact hladder c hc (rail_subset_ladder ((present_iff hu hc).2 (by decide : (7 : Fin 8) ≠ 3))
        (node_mem_rail c (.inl (by decide))))
  rcases exists_joinedIn_plain hD hu (r := r) ⟨hp, hv⟩ with ⟨m, hm, γ, hγ⟩ | ⟨c, hc, hpc⟩
  · exact ⟨range γ, isPreconnected_range γ.continuous, fun _ ⟨t, ht⟩ => ht ▸ (hγ t).1,
      ⟨0, γ.source⟩, m, ⟨1, γ.target⟩, hm⟩
  · exact hladder c hc (rail_subset_ladder ((present_iff hu hc).2 (by decide : (2 : Fin 8) ≠ 3))
      hpc)

namespace Factor

/-- A point of a resolution of a factor that is plain in the whole is plain in the factor. -/
theorem mem_plain_of_resolution {D E : DrawnDiagram} (P : Factor D E) {r : D.State} {x : ℝ × ℝ}
    (hx : x ∈ webSupport (D.resolution r)) (hE : x ∈ plainSupport E) : x ∈ plainSupport D := by
  rcases mem_webSupport_resolution_iff.1 hx with h | ⟨c, hc⟩
  · exact h
  have hcor : FloerLinks.TraceMatching.corners E (P.cross c) =
      FloerLinks.TraceMatching.corners D c := by
    simp only [FloerLinks.TraceMatching.corners, P.over_eq, P.under_eq, P.tail_eq, P.head_eq]
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hE
  have hx' : x ∈ FloerLinks.TraceMatching.corners E (P.cross c) :=
    (E.quad_edge (P.cross c) e (Ne.symm (he (P.cross c)).1) (Ne.symm (he (P.cross c)).2)
      ⟨show x ∈ convexHull ℝ (FloerLinks.TraceMatching.corners E (P.cross c)) by
        rw [hcor]; exact ladder_subset_hull hc, hxe⟩).1
  rw [hcor] at hx'
  refine P.plainSupport_eq ▸ ⟨hE, mem_iUnion.2 ?_⟩
  obtain ⟨f, -, h | h⟩ := exists_end_of_mem_corners hx' <;> rw [h]
  exacts [⟨f, left_mem_segment ℝ _ _⟩, ⟨f, right_mem_segment ℝ _ _⟩]

end Factor

variable {N : ℕ} {D E D' E' : DrawnDiagram}

/-- The factor `D` of `E` and the factor `D'` of `E'` are drawings of one link, the wholes of
another, and the isotopies `ρ` and `Ω` of the redrawings follow the links with their chain maps. -/
structure IsRedrawn (P : Factor D E) (P' : Factor D' E') (ρ Ω : PlaneIsotopy)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) (F : GradedChainMap N D D' 0)
    (τ : Fin E.numCrossings ≃ Fin E'.numCrossings) (G : GradedChainMap N E E' 0) : Prop where
  /-- The traces of the factor. -/
  traces : IsTraceMap ρ σ F
  /-- The traces of the whole. -/
  wholeTraces : IsTraceMap Ω τ G
  /-- The crossings of the factor are drawn apart. -/
  apart : CrossingsApart D
  /-- And those of the redrawn factor. -/
  apart' : CrossingsApart D'
  /-- The placements and the links. -/
  placed : ∃ (h h₂ g g₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (m : ℕ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
    Draws D L h ∧ Draws D' L g ∧ EqOn h₂ h (diagramSupport D) ∧ EqOn g₂ g (diagramSupport D') ∧
      Follows D h g ρ ∧ Follows E h₂ g₂ Ω

namespace IsRedrawn

variable {P : Factor D E} {P' : Factor D' E'} {ρ Ω : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {F : GradedChainMap N D D' 0}
  {τ : Fin E.numCrossings ≃ Fin E'.numCrossings} {G : GradedChainMap N E E' 0}
  (R : IsRedrawn P P' ρ Ω σ F τ G)

include R

theorem renumbering (c : Fin D.numCrossings) : τ (P.cross c) = P'.cross (σ c) := by
  obtain ⟨h, h₂, g, g₂, m, L, hD, hD', hh, hg, hρ, hΩ⟩ := R.placed
  exact P.renumbering P' hD hD' hh hg hρ hΩ R.wholeTraces.plain R.apart R.apart' R.traces
    R.wholeTraces c

theorem plain_mem {x : ℝ × ℝ} (hx : x ∈ plainSupport D) : Ω.toFun 1 x ∈ plainSupport D' := by
  obtain ⟨h, h₂, g, g₂, m, L, hD, hD', hh, hg, hρ, hΩ⟩ := R.placed
  exact (P.follows P' hD hD' hh hg hρ hΩ R.wholeTraces.plain hx).1

/-- **Resolutions of the factor are followed.** -/
theorem image_subset {r : D.State} {u : D'.State} {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    (hsub : Ω.toFun 1 '' webSupport (D.resolution r) ⊆ webSupport (D'.resolution u) ∪ S)
    (hdis : Disjoint (webSupport (D'.resolution u)) S) :
    Ω.toFun 1 '' webSupport (D.resolution r) ⊆ webSupport (D'.resolution u) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨C, hC, hCsub, hpC, m, hmC, hm⟩ :=
    exists_connected_plain R.apart R.traces.uncoloured hp
  have hcl : IsClosed (webSupport (D'.resolution u)) := isClosed_iUnion_of_finite fun e => by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  refine (isPreconnected_iff_subset_of_disjoint_closed.1
    (hC.image _ (Ω.toFun 1).continuous.continuousOn) _ S hcl hS
    ((image_mono hCsub).trans hsub) (by rw [hdis.inter_eq, inter_empty])).resolve_right
      (fun h => ?_) (mem_image_of_mem _ hpC)
  exact Set.disjoint_left.1 hdis (mem_webSupport_resolution_iff.2 (.inl (R.plain_mem hm)))
    (h (mem_image_of_mem _ hmC))

/-- **The two traces have one map.** -/
theorem foamMap_eq {r : D.State} {u : D'.State}
    {W A : FoamBetween (D.resolution r) (D'.resolution u)} (hW : IsTraceFoam ρ W)
    (hA : IsTraceFoam Ω A) : StateSpace.foamMap N ℤ W = StateSpace.foamMap N ℤ A := by
  refine FloerLinks.TraceMatching.foamMap_eq hW hA (sameEnds_of_respects R.apart
    R.traces.uncoloured hW hA ?_)
  obtain ⟨h, h₂, g, g₂, m, L, hD, hD', hh, hg, hρ, hΩ⟩ := R.placed
  have him : ∀ S : Set (ℝ × ℝ), ρ.toFun 1 '' S = Ω.toFun 1 '' S →
      (ρ.toFun 1).trans (Ω.toFun 1).symm '' S = S := fun S e => by
    show ((Ω.toFun 1).symm ∘ ρ.toFun 1) '' S = S
    rw [image_comp, e, ← image_comp, Homeomorph.symm_comp_self, image_id]
  have hplainΩ : Ω.toFun 1 '' plainSupport D = plainSupport D' := by
    refine Subset.antisymm (fun _ ⟨x, hx, e⟩ => e ▸ R.plain_mem hx) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := R.wholeTraces.plain.symm.subset (P'.plainSupport_eq ▸ hy).1
    obtain ⟨x', hx', e⟩ := (image_webSupport hA).symm.subset
      (mem_webSupport_resolution_iff.2 (.inl hy))
    obtain rfl := (Ω.toFun 1).injective e
    exact ⟨x', P.mem_plain_of_resolution hx' hx, rfl⟩
  have hplain := him _ (R.traces.plain.trans hplainΩ.symm)
  refine ⟨him _ ((image_webSupport hW).trans (image_webSupport hA).symm), hplain,
    fun c z hz => ?_, fun x hx => ?_⟩
  · show (Ω.toFun 1).symm (ρ.toFun 1 z) = z
    rw [Homeomorph.symm_apply_eq]
    obtain ⟨o₁, o₂, u₁, u₂⟩ := R.traces.corner c
    have hc := R.wholeTraces.corner (P.cross c)
    simp only [R.renumbering, P.over_eq, P.under_eq, P.tail_eq, P.head_eq, P'.over_eq,
      P'.under_eq, P'.tail_eq, P'.head_eq] at hc
    obtain ⟨o₁', o₂', u₁', u₂'⟩ := hc
    rcases hz with rfl | rfl | rfl | rfl
    exacts [o₁.trans o₁'.symm, o₂.trans o₂'.symm, u₁.trans u₁'.symm, u₂.trans u₂'.symm]
  · set z := (ρ.toFun 1).trans (Ω.toFun 1).symm x with hz
    have hzD : z ∈ plainSupport D := hplain.subset ⟨x, hx, rfl⟩
    have e : Ω.toFun 1 z = ρ.toFun 1 x := (Ω.toFun 1).apply_symm_apply _
    have hzsupp := (mem_freeSupport_of_plain hzD).1
    have hj := P.joinedIn hh hzsupp (z := g₂ (Ω.toFun 1 z))
      (by simpa only [hh hzsupp] using hΩ z (P.plainSupport_eq ▸ hzD).1)
    rw [e, hg (mem_freeSupport_of_plain (R.traces.plain.subset ⟨x, hx, rfl⟩)).1] at hj
    obtain ⟨γ, hγ⟩ := (hρ x hx).trans hj.symm
    refine ⟨(γ.map h.symm.continuous).cast (h.symm_apply_apply _).symm
      (h.symm_apply_apply _).symm, fun t => ?_⟩
    obtain ⟨w, hw, hwt⟩ := hγ t
    show h.symm (γ t) ∈ freeSupport D
    rwa [← hwt, Homeomorph.symm_apply_apply]

end IsRedrawn

end FurtherProofs.SplitProduct
