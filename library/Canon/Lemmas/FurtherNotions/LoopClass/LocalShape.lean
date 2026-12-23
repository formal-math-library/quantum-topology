/-
The image of a generic closed curve is a curve diagram.
-/
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.Moves.FlatArc
import Canon.Lemmas.MarkedSurface.Moves.TransverseFamily
import Canon.Lemmas.FurtherNotions.LoopClass.CornerChart

/-!
# The image of a generic closed curve

Near a point through which a generic closed curve passes once, its image is an arc, which is a
line in a planar chart because arcs of a surface are locally flat; near a double point it is a
cross.  So the image is a curve diagram, and its crossings are the double points of the curve.

* `FurtherNotions.LoopClass.IsGenericLoop.isCurveDiagram`
* `FurtherNotions.LoopClass.IsGenericLoop.isCrossing_iff`
-/

open Set Topology MarkedSurface

namespace FurtherNotions.LoopClass

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

namespace IsGenericLoop

variable {c : ℝ → S} {T : ℝ}

/-- Near a point through which a generic closed curve passes once, its image is a line. -/
theorem planarAt_line (h : IsGenericLoop c T) (E : OpenPartialHomeomorph S ℂ) {s : ℝ}
    (hE : c s ∈ E.source) (hs : ∀ t, c t = c s → Congruent T t s) :
    PlanarAt (range c) (c s) {z | z.im = 0} := by
  obtain ⟨δ, hδ, -, hi⟩ := h.exists_injOn s
  have harc := Jordan.IsArc.of_Icc (by linarith : s - δ < s + δ) h.continuous.continuousOn hi
  have hsm : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  refine (planarAt_of_isArc_of_mem_source E harc (mem_image_of_mem c hsm) (fun h1 => ?_)
    (fun h1 => ?_) hE).congr_of_eventually ?_
  · have := hi hsm ⟨le_rfl, by linarith⟩ h1
    linarith
  · have := hi hsm ⟨by linarith, le_rfl⟩ h1
    linarith
  · filter_upwards [eventually_exists_near_of_periodic_of_t2 h.continuous h.pos h.periodic {s}
      (p := c s) (fun t ht => ⟨s, Finset.mem_singleton_self s, by
        obtain ⟨n, hn⟩ := hs t ht
        exact ⟨n, by rw [hn]; ring⟩⟩) hδ] with x hx
    refine ⟨fun hxc => image_subset_range c _ hxc, fun hxc => ?_⟩
    obtain ⟨τ, hτ, t, ht, rfl⟩ := hx hxc
    rw [Finset.mem_singleton.1 hτ]
    have h1 := abs_lt.1 ht
    exact mem_image_of_mem c ⟨by linarith, by linarith⟩

/-- Near a double point the image of a generic closed curve is a cross. -/
theorem planarAt_cross (h : IsGenericLoop c T) {s t : ℝ} (hc : c s = c t)
    (hn : ¬ Congruent T s t) : PlanarAt (range c) (c s) cross := by
  obtain ⟨t', ht', h1⟩ := Congruent.exists_mem_Ico h.pos s t
  have hst : s < t' := lt_of_le_of_ne ht'.1 fun h2 => hn (h2 ▸ h1)
  obtain ⟨e, η, he, -⟩ := h.exists_isCornerChart hst ht'.2 (hc.trans (h.apply_eq h1.symm))
    isOpen_univ (mem_univ _)
  exact ⟨e, he.mem, he.apply_eq, (image_inter_source_eq_iff e).2 he.mem_range_iff⟩

/-- **The image of a generic closed curve is a curve diagram,** if the curve runs in the interior
of the surface and avoids the marked points. -/
theorem isCurveDiagram (h : IsGenericLoop c T)
    (hE : ∀ u, ∃ E : OpenPartialHomeomorph S ℂ, c u ∈ E.source) (hM : ∀ u, c u ∉ M) :
    IsCurveDiagram M (range c) where
  isCompact := h.periodic.compact_of_continuous h.pos.ne' h.continuous
  unmarked := by
    rintro _ ⟨s, rfl⟩ -
    by_cases hs : ∀ t, c t = c s → Congruent T t s
    · obtain ⟨E, hEs⟩ := hE s
      exact Or.inl (h.planarAt_line E hEs hs)
    · push Not at hs
      obtain ⟨t, ht, hn⟩ := hs
      exact Or.inr (h.planarAt_cross ht.symm fun h1 => hn h1.symm)
  marked := by
    rintro _ ⟨s, rfl⟩ hs
    exact absurd hs (hM s)
  finite_marked := by
    have h1 : range c ∩ M = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨s, rfl⟩, hs⟩
      exact hM s hs
    rw [h1]
    exact finite_empty

/-- **The crossings of the image of a generic closed curve are its double points.** -/
theorem isCrossing_iff (h : IsGenericLoop c T)
    (hE : ∀ u, ∃ E : OpenPartialHomeomorph S ℂ, c u ∈ E.source) (hM : ∀ u, c u ∉ M) {p : S} :
    IsCrossing M (range c) p ↔ ∃ s t, c s = p ∧ c t = p ∧ ¬ Congruent T s t := by
  constructor
  · rintro ⟨⟨s, rfl⟩, -, hcr⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨E, hEs⟩ := hE s
    exact (h.planarAt_line E hEs fun t ht => hcon t s ht rfl).not_cross hcr
  · rintro ⟨s, t, rfl, hts, hn⟩
    exact ⟨mem_range_self s, hM s, h.planarAt_cross hts.symm hn⟩

end IsGenericLoop

end FurtherNotions.LoopClass
