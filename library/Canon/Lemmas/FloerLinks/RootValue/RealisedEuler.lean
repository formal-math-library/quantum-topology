/-
The points of foams that realise a piece in a disc.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Convex.Topology

/-!
# The points of a realised piece

A foam that is a given piece over a strictly convex disc and walls outside has for points those of
the piece and the closure of the walls over the web off the disc, however the walls are
triangulated and whatever the dots.

* `FloerLinks.RootValue.foamSupport_of_isRealizedBy`: the points of a realisation.
-/

namespace FloerLinks.RootValue

open GlFoam GlFoam.Triangulation FoamCat Set

variable {N : ℕ} {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- The points of a foam that realises a piece. -/
theorem foamSupport_of_isRealizedBy (hU : StrictConvex ℝ U) {T : LocalTerm N}
    {W : FoamBetween Γ Γ'} (h : T.IsRealizedBy U W) :
    foamSupport W = T.support ∪ closure ((webSupport Γ \ U) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨hpieces, hout, hwalls, -, -⟩ := h
  have hcl : IsClosed (foamSupport W) := isClosed_iUnion_of_finite fun t =>
    ((finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  refine subset_antisymm (fun q hq => ?_) (union_subset (fun q hq => ?_) ?_)
  · obtain ⟨t, ht⟩ := mem_iUnion.1 hq
    by_cases hall : ∀ i, (W.vertex t i).1 ∈ U
    · refine .inl (mem_iUnion₂.2
        ⟨(fun i => W.vertex t (i + 0), W.thickness (W.toFoam.facet t)), ?_, by simpa using ht⟩)
      rw [hpieces]
      exact ⟨t, 0, hall, rfl, rfl⟩
    · obtain ⟨k, hk⟩ := not_forall.1 hall
      refine .inr ?_
      set v := W.vertex t k
      have hseg : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap q v s ∈
          (webSupport Γ \ interior U) ×ˢ Icc (0 : ℝ) 1 := fun s hs =>
        hout t ⟨k, hk⟩ ((convex_convexHull ℝ _).segment_subset ht
          (subset_convexHull ℝ _ ⟨k, rfl⟩) (segment_eq_image_lineMap ℝ q v ▸ ⟨s, hs, rfl⟩))
      by_cases hqU : q.1 ∈ U
      · -- the open segment to the vertex off the disc stays off the disc
        have hproj : ∀ u : ℝ, (AffineMap.lineMap q v u).1 = AffineMap.lineMap q.1 v.1 u :=
          fun u => by simp [AffineMap.lineMap_apply_module]
        have hne : q.1 ≠ v.1 := fun e => hk (e ▸ hqU)
        have hoff : AffineMap.lineMap q v '' Ioc (0 : ℝ) 1 ⊆
            (webSupport Γ \ U) ×ˢ Icc (0 : ℝ) 1 := by
          rintro _ ⟨s, hs, rfl⟩
          refine ⟨⟨(hseg s (Ioc_subset_Icc_self hs)).1.1, fun hsU => ?_⟩,
            (hseg s (Ioc_subset_Icc_self hs)).2⟩
          rw [hproj] at hsU
          have hne' : q.1 ≠ AffineMap.lineMap q.1 v.1 s := fun e => hs.1.ne
            (AffineMap.lineMap_injective ℝ hne ((AffineMap.lineMap_apply_zero q.1 v.1).trans e))
          have hmid : AffineMap.lineMap q.1 v.1 (s / 2) ∈ interior U := by
            refine hU.openSegment_subset hqU hsU hne' ?_
            rw [openSegment_eq_image_lineMap]
            exact ⟨1 / 2, by norm_num, by simp only [AffineMap.lineMap_apply_module]; module⟩
          have := (hseg (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.2
          rw [hproj] at this
          exact this hmid
        have h0 : q ∈ closure (AffineMap.lineMap q v '' Ioc (0 : ℝ) 1) := by
          refine image_closure_subset_closure_image AffineMap.lineMap_continuous ⟨0, ?_, by simp⟩
          rw [closure_Ioc zero_ne_one]
          exact ⟨le_rfl, zero_le_one⟩
        exact closure_mono hoff h0
      · have h1 := hseg 0 ⟨le_rfl, zero_le_one⟩
        rw [AffineMap.lineMap_apply_zero] at h1
        exact subset_closure ⟨⟨h1.1.1, hqU⟩, h1.2⟩
  · obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 hq
    rw [hpieces] at hp
    obtain ⟨t, r, -, e, -⟩ := hp
    refine mem_iUnion.2 ⟨t, convexHull_mono ?_ hq⟩
    rw [e]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · exact closure_minimal hwalls hcl

end FloerLinks.RootValue
