/-
The marked points of the cuts which are drawn in a chart.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Moves
import Canon.Lemmas.Surface.TypeCompact

/-!
# Marked points of drawn cuts

A chart which draws a marking shows its cuts and edges.  Where distinguished edges are drawn to a
cut, they show the marked point of the cut as well.

## Main results

* `FurtherTheorems.MaximalMarkings.mem_points_of_mem_edge`: edges meet the cuts in marked points only.
* `FurtherTheorems.MaximalMarkings.IsDrawnBelow.mem_points`: the marked point of a drawn cut.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {R : ℝ} {a : Finset ℂ} {D : Set (Set ℂ)} {K : Set ℂ} {q w : ℂ}
  {φ : ℂ → S} {U : Set S}

/-- An edge of a marking meets the cuts in marked points only. -/
theorem mem_points_of_mem_edge (M : Marking X) {A c : Set S} (hA : A ∈ M.edges) (hc : c ∈ M.curves)
    {x : S} (hxA : x ∈ A) (hxc : x ∈ c) : x ∈ M.points := by
  obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M hA
  rcases isPieceStar M hU with ⟨R, a, G, D, φ, hG, hφ, rfl, he, -⟩ | ⟨-, he, -⟩
  · obtain ⟨ha, -, v, hv, hv', rfl, -⟩ := hG
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := he.subset hAU
    obtain ⟨z, hz, rfl⟩ := hxA
    by_cases hzp : z = p
    · subst hzp
      refine (hφ.2.2.2.2.2 hp).resolve_right fun h => ?_
      exact disjoint_left.1 (M.disjoint_boundary c hc) hxc (X.markedPoints_subset h)
    · exact ((mem_region.1 (subset_region hU (mem_image_of_mem φ
        (segment_sdiff_subset ha hv hv' hp ⟨hz, hzp⟩)))).2 c hc hxc).elim
  · exact (he.subset hAU).elim

/-- A subsurface which contains a cut and a point off the cuts has a distinguished edge. -/
theorem exists_mem_distinguished (hU : M.IsAdapted U) {c : Set S} (hc : c ∈ M.curves) {y : S}
    (hyc : y ∈ c) (hyU : y ∈ U) {x : S} (hx : x ∈ region I M.curves) (hxU : x ∈ U) :
    ∃ A, A ∈ seamsIn M.distinguished U := by
  have := X.t2Space
  have hV : IsCutComponent I M.curves (connectedComponentIn (region I M.curves) x) := ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hU⟩ := hU
  have hVU := subset_of_isPreconnected hU (isConnected_of_isCutComponent hV).isPreconnected
    ((subset_region hV).trans (region_anti hC)) ⟨x, mem_connectedComponentIn hx, hxU⟩
  rcases isPieceStar M hV with ⟨R, a, G, D, φ, hG, -, hφV, -, hd⟩ | ⟨hT, -⟩
  · obtain ⟨-, -, v, -, -, -, rfl⟩ := hG
    have hA := hd.superset (mem_image_of_mem _ rfl)
    exact ⟨_, hA.1, hA.2.mono (inter_subset_inter_right _ hVU)⟩
  · have := hT.compactSpace
    have hcl : IsClopen (connectedComponentIn (region I M.curves) x) :=
      ⟨(isCompact_iff_compactSpace.2 this).isClosed,
        (isCutSystem M).isOpen_piece Subset.rfl hV⟩
    exact ((mem_region.1 (subset_region hV ((isConnected_of_isCutComponent hU).isPreconnected
      |>.subset_isClopen hcl ⟨x, hxU, mem_connectedComponentIn hx⟩ hyU))).2 c hc hyc).elim

/-- The marked points off the only cut drawn in a chart are those outside the chart. -/
theorem IsDrawnBelow.points_sdiff_image (h : IsDrawnBelow M R a {K} D φ) :
    M.points \ φ '' K = M.points \ φ '' openHoledDisc R a := by
  obtain ⟨-, hφ, hK, hc, -⟩ := h
  rw [sUnion_singleton] at hK
  rw [image_singleton] at hc
  ext x
  refine and_congr_right fun hx => not_congr ⟨fun h => image_mono hK h, fun h => ?_⟩
  obtain ⟨d, hd, hxd⟩ := M.points_subset hx
  have : d = φ '' K := hc.subset ⟨hd, by_contra fun hdU =>
    (mem_region.1 (subset_region hφ.2.2.1 h)).2 d ⟨hd, hdU⟩ hxd⟩
  exact this ▸ hxd

/-- The distinguished edges end at the cut drawn in a chart if they are drawn to it. -/
theorem IsDrawnBelow.mem_points (h : IsDrawnBelow M R a {K} {s | q ∈ s} φ)
    (hq : q ∈ K) (hw : w ∈ openHoledDisc R a) (hwK : w ∉ K) : φ q ∈ M.points := by
  obtain ⟨-, hφ, hK, hc, he⟩ := h
  rw [sUnion_singleton] at hK
  rw [image_singleton] at hc
  have hcM := (hc.superset rfl).1
  have hx : φ w ∈ region I M.curves := by
    refine mem_region.2 ⟨(mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem φ hw))).1,
      fun d hd hwd => ?_⟩
    by_cases hdU : d ⊆ φ '' openHoledDisc R a
    · obtain ⟨z, hz, e⟩ := (show d = φ '' K from hc.subset ⟨hd, hdU⟩) ▸ hwd
      exact hwK (hφ.2.1 (hK hz) hw e ▸ hz)
    · exact (mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem φ hw))).2 d ⟨hd, hdU⟩ hwd
  obtain ⟨A, hA⟩ := exists_mem_distinguished ⟨_, sep_subset _ _, hφ.2.2.1⟩ hcM
    (mem_image_of_mem φ hq) (mem_image_of_mem φ (hK hq)) hx (mem_image_of_mem φ hw)
  obtain ⟨s, -, -, rfl, hs⟩ := he A ⟨M.distinguished_subset hA.1, hA.2⟩
  exact mem_points_of_mem_edge M (M.distinguished_subset hA.1) hcM (mem_image_of_mem φ (hs.1 hA.1))
    (mem_image_of_mem φ hq)

end FurtherTheorems.MaximalMarkings
