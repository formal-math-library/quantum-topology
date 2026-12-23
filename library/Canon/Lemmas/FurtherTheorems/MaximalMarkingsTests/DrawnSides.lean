/-
The two sides of a cut which is drawn in a chart.
-/
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic
import Canon.Lemmas.Surface.TypeCompact

/-!
# The two sides of a drawn cut

A chart of a part of a surface may draw a marking which has one cut there, a round circle.  This cut
separates the inside of the circle from its outside.  Each side has its own distinguished edge, so a
point which is drawn on all distinguished edges does not lie off the cut.

## Main results

* `FurtherTheorems.MaximalMarkings.not_isPreconnected_region`: a drawn cut separates.
* `FurtherTheorems.MaximalMarkings.mem_closedBall_of_drawn`: common points of all distinguished edges.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {R : ℝ} {a : Finset ℂ} {V : Set S} {b q z : ℂ} {r : ℝ}
  {φ : ℂ → S}

/-- Points off the drawn cut lie in pieces. -/
theorem mem_region_of_drawn
    (hφ : IsPieceChart X {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc R a} V R a φ)
    (hK : sphere b r ⊆ openHoledDisc R a)
    (hc : {c ∈ M.curves | c ⊆ φ '' openHoledDisc R a} = {φ '' sphere b r})
    (hz : z ∈ openHoledDisc R a) (hzK : z ∉ sphere b r) : φ z ∈ region I M.curves := by
  have hwr := mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem φ hz))
  refine mem_region.2 ⟨hwr.1, fun d hd hwd => ?_⟩
  by_cases hdU : d ⊆ φ '' openHoledDisc R a
  · obtain ⟨y, hy, e⟩ := (show d = φ '' sphere b r from hc.subset ⟨hd, hdU⟩) ▸ hwd
    exact hzK (hφ.2.1 (hK hy) hz e ▸ hy)
  · exact hwr.2 d ⟨hd, hdU⟩ hwd

/-- The piece of a point inside the drawn cut lies inside. -/
theorem component_subset_of_drawn
    (hφ : IsPieceChart X {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc R a} V R a φ)
    (hK : sphere b r ⊆ openHoledDisc R a)
    (hc : {c ∈ M.curves | c ⊆ φ '' openHoledDisc R a} = {φ '' sphere b r})
    (hz : z ∈ openHoledDisc R a ∩ ball b r) :
    connectedComponentIn (region I M.curves) (φ z) ⊆ φ '' (openHoledDisc R a ∩ ball b r) := by
  have := X.t2Space
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  have ho := isOpen_openHoledDisc R a
  have hx := mem_region_of_drawn hφ hK hc hz.1 fun h => (mem_ball.1 hz.2).ne (mem_sphere.1 h)
  have hopen : ∀ W ⊆ openHoledDisc R a, IsOpen W → IsOpen (φ '' W) := fun W hW hWo =>
    isOpen_image_of_injOn hWo (hφ.1.mono (hW.trans (openHoledDisc_subset R a))) (hφ.2.1.mono hW)
      fun w hw => isPlanarAt_of_isInteriorPoint I X.finrank_eq_two
        ((I.isInteriorPoint_iff_not_isBoundaryPoint _).2
          (mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem φ (hW hw)))).1)
  have hV : IsCutComponent I M.curves (connectedComponentIn (region I M.curves) (φ z)) :=
    ⟨φ z, hx, rfl⟩
  have hzV := mem_connectedComponentIn hx
  refine (isConnected_of_isCutComponent hV).isPreconnected.subset_left_of_subset_union
    (hopen _ inter_subset_left (ho.inter isOpen_ball))
    (hopen _ sdiff_subset (ho.sdiff (isClosed_closedBall (x := b) (ε := r)))) ?_ (fun x hxV => ?_)
    ⟨φ z, hzV, mem_image_of_mem φ hz⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, e⟩
    exact hy.2 (hφ.2.1 hy.1 hw.1 e ▸ ball_subset_closedBall hw.2)
  · obtain ⟨w, hw, rfl⟩ := subset_of_isPreconnected hφ.2.2.1
      (isConnected_of_isCutComponent hV).isPreconnected
      ((subset_region hV).trans (region_anti (sep_subset _ _)))
      ⟨φ z, hzV, mem_image_of_mem φ hz.1⟩ hxV
    rcases lt_trichotomy (dist w b) r with h | h | h
    · exact .inl (mem_image_of_mem φ ⟨hw, h⟩)
    · exact ((mem_region.1 (subset_region hV hxV)).2 _ (hc.superset rfl).1
        (mem_image_of_mem φ h)).elim
    · exact .inr (mem_image_of_mem φ ⟨hw, fun h' => (mem_closedBall.1 h').not_gt h⟩)

/-- **A drawn cut separates.**  If there are points inside and outside the cut, then the cuts leave
more than one piece. -/
theorem not_isPreconnected_region
    (hφ : IsPieceChart X {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc R a} V R a φ)
    (hK : sphere b r ⊆ openHoledDisc R a)
    (hc : {c ∈ M.curves | c ⊆ φ '' openHoledDisc R a} = {φ '' sphere b r})
    (hz : z ∈ openHoledDisc R a ∩ ball b r) (hq : q ∈ openHoledDisc R a \ closedBall b r) :
    ¬ IsPreconnected (region I M.curves) := fun h => by
  have hqr := mem_region_of_drawn hφ hK hc hq.1 fun h => hq.2 (sphere_subset_closedBall h)
  have hzr := mem_region_of_drawn hφ hK hc hz.1 fun h => (mem_ball.1 hz.2).ne (mem_sphere.1 h)
  obtain ⟨w, hw, e⟩ := component_subset_of_drawn hφ hK hc hz
    (h.connectedComponentIn hzr ▸ hqr)
  exact hq.2 (hφ.2.1 hw.1 hq.1 e ▸ ball_subset_closedBall hw.2)

/-- A point which is drawn on all distinguished edges does not lie outside a round cut. -/
theorem mem_closedBall_of_drawn
    (hφ : IsPieceChart X {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc R a} V R a φ)
    (hK : sphere b r ⊆ openHoledDisc R a) (hr : 0 < r)
    (hc : {c ∈ M.curves | c ⊆ φ '' openHoledDisc R a} = {φ '' sphere b r})
    (hb : (openHoledDisc R a ∩ ball b r).Nonempty)
    (he : ∀ A ∈ seamsIn M.edges (φ '' openHoledDisc R a), ∃ s, φ '' s = A ∧
      (A ∈ M.distinguished ↔ q ∈ s)) (hq : q ∈ openHoledDisc R a) : q ∈ closedBall b r := by
  have := X.t2Space
  obtain ⟨z, hz⟩ := hb
  have hx := mem_region_of_drawn hφ hK hc hz.1 fun h => (mem_ball.1 hz.2).ne (mem_sphere.1 h)
  have hV : IsCutComponent I M.curves (connectedComponentIn (region I M.curves) (φ z)) :=
    ⟨φ z, hx, rfl⟩
  have hVW := component_subset_of_drawn hφ hK hc hz
  have hs := isPieceStar M hV
  rcases id hs with ⟨R', a', G, D, ψ, ⟨-, -, v, -, -, -, rfl⟩, -, -, -, hd⟩ | ⟨hT, -⟩
  · -- the distinguished edge inside the cut
    have hA := hd.superset (mem_image_of_mem _ rfl)
    have hA' := hs.edges.2 _ (hs.edges.1 hA)
    obtain ⟨s, hsA, hsq⟩ := he _ ⟨M.distinguished_subset hA.1,
      hA'.1.mono (inter_subset_inter_right _ (hVW.trans (image_mono inter_subset_left)))⟩
    have hcl : closure (openHoledDisc R a ∩ ball b r) ⊆ holedDisc R a := closure_minimal
      (inter_subset_left.trans (openHoledDisc_subset R a)) (isCompact_holedDisc R a).isClosed
    obtain ⟨y, hy, e⟩ := closure_minimal (hVW.trans (image_mono subset_closure))
      (((isCompact_holedDisc R a).of_isClosed_subset isClosed_closure hcl).image_of_continuousOn
        (hφ.1.mono hcl)).isClosed (hA'.2 (hsA ▸ mem_image_of_mem φ (hsq.1 hA.1)))
    rw [← hφ.2.1 (mem_open_of_apply_mem hφ (hcl hy) (e ▸ mem_image_of_mem φ hq)) hq e]
    exact closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hy
  · -- a closed sphere is a whole component
    have := hT.compactSpace
    have hcl : IsClopen (connectedComponentIn (region I M.curves) (φ z)) :=
      ⟨(isCompact_iff_compactSpace.2 this).isClosed, (isCutSystem M).isOpen_piece Subset.rfl hV⟩
    obtain ⟨k, hk⟩ := NormedSpace.sphere_nonempty (x := b) (r := r) |>.2 hr.le
    exact ((mem_region.1 (subset_region hV ((isConnected_of_isCutComponent hφ.2.2.1).isPreconnected
      |>.subset_isClopen hcl ⟨φ z, mem_image_of_mem φ hz.1, mem_connectedComponentIn hx⟩
      (mem_image_of_mem φ (hK hk))))).2 _ (hc.superset rfl).1 (mem_image_of_mem φ hk)).elim

end FurtherTheorems.MaximalMarkings
