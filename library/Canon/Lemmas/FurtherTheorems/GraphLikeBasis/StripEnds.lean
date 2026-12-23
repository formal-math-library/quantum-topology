/-
The ends of the strips of a banded graph.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkDisc

/-!
# The ends of the strips

The strips of a banded graph meet each other nowhere, and the discs of the vertices in their ends.

## Main results

* `FurtherTheorems.GraphLikeBasis.mem_stripEnd_of_mem_disc`: a strip and a disc.
* `FurtherTheorems.GraphLikeBasis.isPreconnected_edgeStrip_sdiff`: a strip without an end.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE}

variable (G)

/-- The points of the rectangle on one of its two ends. -/
theorem end_mem (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((if b then 1 else 0, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨by cases b <;> simp, hs⟩

/-- The end of a strip is a part of it. -/
theorem stripEnd_subset (h : Fin nE × Bool) : stripEnd G h ⊆ edgeStrip G h.1 := by
  rintro _ ⟨s, hs, rfl⟩
  exact mem_image_of_mem _ (end_mem h.2 hs)

/-- The end of a strip lies in the disc of its vertex. -/
theorem stripEnd_subset_disc (h : Fin nE × Bool) : stripEnd G h ⊆ G.disc (G.ends h.1 h.2) := by
  rintro _ ⟨s, hs, rfl⟩
  exact ((G.strip_inter_disc h.1 _).superset ⟨h.2, rfl, s, hs, rfl⟩).2

variable {G}

/-- Strips of different edges are disjoint. -/
theorem eq_of_mem_edgeStrip {e e' : Fin nE} {x : F} (hx : x ∈ edgeStrip G e)
    (hx' : x ∈ edgeStrip G e') : e = e' := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨q', hq', h⟩ := hx'
  exact (G.strip_injective e e' q hq q' hq' h.symm).1

/-- A strip meets a disc in its ends there. -/
theorem mem_stripEnd_of_mem_disc {e : Fin nE} {u : Fin nV} {x : F} (hx : x ∈ edgeStrip G e)
    (hxu : x ∈ G.disc u) : ∃ b, G.ends e b = u ∧ x ∈ stripEnd G (e, b) := by
  obtain ⟨b, hb, s, hs, rfl⟩ := (G.strip_inter_disc e u).subset ⟨hx, hxu⟩
  exact ⟨b, hb, s, hs, rfl⟩

/-- Different ends of strips are disjoint. -/
theorem eq_of_mem_stripEnd {h h' : Fin nE × Bool} {x : F} (hx : x ∈ stripEnd G h)
    (hx' : x ∈ stripEnd G h') : h = h' := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨s', hs', he⟩ := hx'
  obtain ⟨h1, h2⟩ := G.strip_injective _ _ _ (end_mem h'.2 hs') _ (end_mem h.2 hs) he
  refine Prod.ext h1.symm ?_
  have h3 := congrArg Prod.fst h2
  cases h5 : h.2 <;> cases h4 : h'.2 <;> simp_all

/-- A strip is connected. -/
theorem isPreconnected_edgeStrip (e : Fin nE) : IsPreconnected (edgeStrip G e) :=
  (((convex_Icc _ _).prod (convex_Icc _ _)).isPreconnected).image _
    (G.contMDiffOn_strip e).continuousOn

/-- A strip without one of its ends is connected, and the end is in its closure. -/
theorem isPreconnected_edgeStrip_sdiff (h : Fin nE × Bool) :
    IsPreconnected (edgeStrip G h.1 \ stripEnd G h) ∧
      stripEnd G h ⊆ closure (edgeStrip G h.1 \ stripEnd G h) := by
  obtain ⟨e, b⟩ := h
  obtain ⟨I, hI, hIc, hIm⟩ : ∃ I : Set ℝ, Convex ℝ I ∧ closure I = Icc 0 1 ∧
      ∀ t, t ∈ I ↔ t ∈ Icc (0 : ℝ) 1 ∧ t ≠ if b then 1 else 0 := by
    cases b
    · refine ⟨Ioc 0 1, convex_Ioc _ _, closure_Ioc (zero_ne_one' ℝ), fun t => ?_⟩
      simp only [mem_Ioc, mem_Icc, Bool.false_eq_true, if_false]
      exact ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩, fun h => ⟨lt_of_le_of_ne h.1.1 h.2.symm, h.1.2⟩⟩
    · refine ⟨Ico 0 1, convex_Ico _ _, closure_Ico (zero_ne_one' ℝ), fun t => ?_⟩
      simp only [mem_Ico, mem_Icc, if_true]
      exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2.ne⟩, fun h => ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩⟩
  have hcl : closure (I ×ˢ Icc (-1 : ℝ) 1) = Icc 0 1 ×ˢ Icc (-1) 1 := by
    rw [closure_prod_eq, hIc, isClosed_Icc.closure_eq]
  have heq : edgeStrip G e \ stripEnd G (e, b) = G.strip e '' (I ×ˢ Icc (-1) 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, hx⟩
      refine mem_image_of_mem _ ⟨(hIm t).2 ⟨ht, fun h => hx ⟨s, hs, ?_⟩⟩, hs⟩
      rw [show t = _ from h]
    · rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨((hIm t).1 ht).1, hs⟩, fun ⟨s', hs', he⟩ => ((hIm t).1 ht).2 ?_⟩
      exact (congrArg Prod.fst (G.strip_injective e e _ (end_mem b hs') _
        ⟨((hIm t).1 ht).1, hs⟩ he).2).symm
  have hc := (G.contMDiffOn_strip e).continuousOn
  rw [heq]
  refine ⟨(hI.prod (convex_Icc _ _)).isPreconnected.image _ (hc.mono (hcl ▸ subset_closure)), ?_⟩
  refine (stripEnd_subset G (e, b)).trans ?_
  rw [← hcl] at hc
  simpa only [hcl] using hc.image_closure

/-- The end of a strip is a closed connected set with at least two points. -/
theorem isCompact_stripEnd (h : Fin nE × Bool) : IsCompact (stripEnd G h) ∧
    IsPreconnected (stripEnd G h) ∧ (stripEnd G h).Nontrivial := by
  have hc : ContinuousOn (fun s : ℝ => G.strip h.1 (if h.2 then 1 else 0, s)) (Icc (-1) 1) :=
    (G.contMDiffOn_strip h.1).continuousOn.comp (by fun_prop) fun s hs => end_mem h.2 hs
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨isCompact_Icc.image_of_continuousOn hc, isPreconnected_Icc.image _ hc, _,
    mem_image_of_mem _ h0, _, mem_image_of_mem _ h1, fun he => ?_⟩
  have := congrArg Prod.snd (G.strip_injective _ _ _ (end_mem h.2 h0) _ (end_mem h.2 h1) he).2
  norm_num at this

end FurtherTheorems.GraphLikeBasis
