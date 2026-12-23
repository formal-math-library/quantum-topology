/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Transport

/-!
# Steps that keep what two frames have in common

A birth, a death or a saddle relates the darts and free loops that two frames have in common.  So
marks at one point lie on related parts of the two codes.

## Main results

* `FurtherTheorems.TangleCobordism.locationFollows_of_tracksStatic`
* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.isMadeBy_of_tracksStatic`
-/

open Set Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*}

/-- A component of the first link that misses the region is a component of the second one. -/
theorem LinksAgreeOff.exists_range_eq {U : Set (EuclideanSpace ℝ (Fin 2))}
    (h : LinksAgreeOff F G U) {i : Fin F.n} (hi : ∀ t, F.diagram i t ∉ U) :
    ∃ j, range (F.diagram i) = range (G.diagram j) := by
  have hπ := Real.two_pi_pos
  obtain ⟨j, ψ, hψ, hm, he⟩ := h.exists_strictMonoOn hπ fun t _ => hi t
  have h0 := left_mem_Icc.2 hπ.le
  have h1 := right_mem_Icc.2 hπ.le
  have he' : ∀ t ∈ Icc 0 (2 * Real.pi), G.diagram j (ψ t) = F.diagram i t := fun t ht => by
    rw [G.isProjectionOf.1, he t ht, F.isProjectionOf.1]
  refine ⟨j, Subset.antisymm ?_ ?_⟩
  · rw [← (F.diagram.periodic i).image_Icc hπ 0, zero_add]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨ψ t, he' t ht⟩
  · obtain ⟨-, k, hk⟩ := G.link.injective
      ((he _ h1).trans (((F.link.periodic i).eq).trans (he 0 h0).symm))
    have h2 : ψ 0 + 2 * Real.pi ≤ ψ (2 * Real.pi) := by
      have h3 : (0 : ℝ) < k := by
        by_contra h3
        nlinarith [hm h0 h1 hπ]
      have h4 : (1 : ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast h3 : (0 : ℤ) < k)
      nlinarith
    rw [← (G.diagram.periodic j).image_Icc hπ (ψ 0)]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hπ.le hψ.continuousOn ⟨hu.1, hu.2.trans h2⟩
    exact ⟨t, (he' t ht).symm⟩

section Location

variable (F)

/-- A point of a component of a link is drawn on that component. -/
theorem planePoint_mem_range (x : CirclePoint F.n) : planePoint F x ∈ range (F.diagram x.1) := by
  obtain ⟨i, t, rfl⟩ := exists_circlePoint_eq x
  exact ⟨t, (planePoint_circlePoint F i t).symm⟩

/-- A point that is met on the way from a crossing to the next one is drawn on the strand. -/
theorem planePoint_mem_strand {d : X.1.Dart} {x : CirclePoint F.n} (hd : X.2.out d = true)
    (hx : Runs (range (dartPoint F)) (dartPoint F (.inl d)) x) : planePoint F x ∈ F.strand d := by
  obtain ⟨δ, hδ, rfl, h⟩ := hx
  have h1 : ∀ θ : ℝ, θ +ᵥ dartPoint F (.inl d) = circlePoint (F.comp d) (F.par d + θ) :=
    fun θ => vadd_circlePoint _ θ _
  refine ⟨δ, hδ.le, ?_, fun θ hθ => ?_⟩
  · rw [h1, planePoint_circlePoint, if_pos hd]
  · rw [if_pos hd, ← circlePoint_mem_range_iff, ← h1]
    exact h θ hθ

/-- A component that meets a component without crossings is that component. -/
theorem eq_loop_of_mem_range {i : Fin F.n} {j : Fin X.1.loops} {p : EuclideanSpace ℝ (Fin 2)}
    (hi : p ∈ range (F.diagram i)) (hj : p ∈ range (F.diagram (F.loop j))) : i = F.loop j := by
  obtain ⟨s, rfl⟩ := hi
  obtain ⟨t, ht⟩ := hj
  by_contra hne
  exact (F.loop j).2 t ⟨i, F.loop j, s, t, ht.symm, rfl, fun h => hne h.1⟩

end Location

variable [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {s : Knot.MovieStep X Y}

/-- Marks at one point lie on parts of the two codes that a step which keeps what the frames have in
common relates. -/
theorem locationFollows_of_tracksStatic (hT : Knot.TracksStatic F G s)
    {x : M.linkMarking.MarkVar} {x' : M'.linkMarking.MarkVar}
    (hx : planePoint F (M.mark (M.linkIndex x)) = planePoint G (M'.mark (M'.linkIndex x')))
    (hs : s.kind = .saddle ∨ ∃ i k, range (F.diagram i) = range (G.diagram k) ∧
      planePoint F (M.mark (M.linkIndex x)) ∈ range (F.diagram i)) :
    DiscMatching.LocationFollows s (M.linkMarking.markLocation x)
      (M'.linkMarking.markLocation x') := by
  have hF := planePoint_mem_range F (M.mark (M.linkIndex x))
  have hG := planePoint_mem_range G (M'.mark (M'.linkIndex x'))
  rcases h : M.linkMarking.markLocation x with d | j <;>
    rcases h' : M'.linkMarking.markLocation x' with d' | j'
  · trivial
  · rw [M.markLocation_eq_inl_iff] at h
    rw [M'.markLocation_eq_inr_iff] at h'
    rw [h', ← hx] at hG
    exact Or.inl ((hT.2.2.2 d j').2 ⟨_, planePoint_mem_strand F h.1 h.2, hG⟩)
  · rw [M.markLocation_eq_inr_iff] at h
    rw [M'.markLocation_eq_inl_iff] at h'
    rw [h, hx] at hF
    exact Or.inl ((hT.2.2.1 j d').2 ⟨_, hF, planePoint_mem_strand G h'.1 h'.2⟩)
  · rw [M.markLocation_eq_inr_iff] at h
    rw [M'.markLocation_eq_inr_iff] at h'
    rw [h] at hF
    rw [h', ← hx] at hG
    have key : ∀ i k, range (F.diagram i) = range (G.diagram k) →
        planePoint F (M.mark (M.linkIndex x)) ∈ range (F.diagram i) → s.loop j j' := by
      intro i k hik hi
      rw [hT.2.1, ← eq_loop_of_mem_range F hi hF, ← eq_loop_of_mem_range G (hik ▸ hi) hG, hik]
    rcases hs with hs | ⟨i, k, hik, hi⟩
    · by_cases h1 : ∃ k, s.loop j k
      · obtain ⟨k, hk⟩ := h1
        exact Or.inl (key _ _ ((hT.2.1 _ _).1 hk) hF)
      · by_cases h2 : ∃ k, s.loop k j'
        · obtain ⟨k, hk⟩ := h2
          exact Or.inl (key _ _ ((hT.2.1 _ _).1 hk) (((hT.2.1 _ _).1 hk) ▸ hG))
        · exact Or.inr ⟨hs, not_exists.1 h1, not_exists.1 h2⟩
    · exact Or.inl (key i k hik hi)

/-- If two marked links agree off a region without crossings, the matching of their marks is made by
a step that keeps what the frames have in common, as soon as the parts in the region have the shape
of the step. -/
theorem MarkedLinksAgreeOff.isMadeBy_of_tracksStatic
    {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar} {U V : Set (EuclideanSpace ℝ (Fin 2))}
    (h : MarkedLinksAgreeOff M M' τ U V) (hT : Knot.TracksStatic F G s)
    (hl : ∀ l, 0 < M.linkMarking.loopMarks l) (hl' : ∀ l, 0 < M'.linkMarking.loopMarks l)
    (hc : ∀ d, F.dartPoint d ∉ V)
    (hs : ∀ x x', x' ∈ τ x → s.kind = .saddle ∨ ∃ i k, range (F.diagram i) = range (G.diagram k) ∧
      planePoint F (M.mark (M.linkIndex x)) ∈ range (F.diagram i))
    (hb : (ofMarks τ).HasDistinctBoundary) (hb' : (ofMarks τ).symm.HasDistinctBoundary)
    (hk : (ofMarks τ).HasShape s.kind) : (ofMarks τ).IsMadeBy s := by
  refine ⟨hl, hl', fun r r' hr => ?_, hb, hb',
    fun x x' hx => locationFollows_of_tracksStatic hT ((h.mem_iff _ _).1 hx).1 (hs x x' hx),
    fun d hd => absurd hd (h.matchEnds_inl_ne_none hc d.1), hk⟩
  obtain ⟨h1, h2⟩ := h.kind_eq_of_mem (fun c h1 => absurd h1 (hc _)) hr
  refine ⟨h1, (mem_matchEnds.1 hr).1, fun c c' h3 h4 => ?_⟩
  obtain ⟨-, h5⟩ := h2 c c' h3 h4
  exact (hT.1 _ _).2
    ⟨h5.dartPoint_eq.symm, h5.sameRay_dartDir h.links (h.dartPoint_notMem (hc _))⟩

end FurtherTheorems.TangleCobordism
