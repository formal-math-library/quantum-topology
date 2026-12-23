/-
The edges of markings by stars.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CirclePoints
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Distinguished
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnPoints
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Moves
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.WithoutCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ZMoves

/-!
# The edges of markings by stars

Any edge may be the distinguished one of its piece, and an edge leads to every marked point of the
boundary.  In an A-move the distinguished edges lead to the cut.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_distinguished`
* `FurtherTheorems.MaximalMarkings.exists_edge_of_markedPoint`
* `FurtherTheorems.MaximalMarkings.cut_of_isDrawnBelow`: the cut of an A-move.
* `FurtherTheorems.MaximalMarkings.exists_isAMove_fourHoles`: an A-move in a sphere with four holes.
-/

open scoped Manifold ContDiff
open Metric Set Topology Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S}

/-- Every edge enters the interior of the surface. -/
theorem seamsIn_interior {𝒢 : GraphFamily} (M : Marking X 𝒢) {T : Set (Set S)} (hT : T ⊆ M.edges) :
    seamsIn T (I.interior S) = T := by
  refine sep_eq_self_iff_mem_true.2 fun A hA => ?_
  obtain ⟨x, hx, hxb⟩ := M.edge_meets A (hT hA)
  exact ⟨x, hx, ModelWithCorners.compl_boundary (I := I) (M := S) ▸ fun h => hxb (.inl h)⟩

/-- Any edge may become a distinguished one. -/
theorem exists_distinguished (M : Marking X) {A : Set S} (hA : A ∈ M.edges) :
    ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧ N.edges = M.edges ∧
      A ∈ N.distinguished := by
  obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M hA
  obtain ⟨N, hc, hp, he, hd, h⟩ := exists_exchange M hU ((isPieceStar M hU).exchange hAU)
  refine ⟨N, hc, hp, edges_eq_of_stars hc fun V hV => ?_, (hd.superset rfl).1⟩
  by_cases e : V = U
  · rw [e, he]
  · exact (h V (hc ▸ hV) e).1

/-- An edge leads to every marked point of the boundary, and it ends there. -/
theorem exists_edge_of_markedPoint (M : Marking X) {q : S} (hq : q ∈ X.markedPoints) :
    ∃ A ∈ M.edges, A ∩ (I.boundary S ∪ ⋃₀ M.curves) = {q} := by
  have := X.t2Space
  have hqb := X.markedPoints_subset hq
  have hO : (⋃₀ M.curves)ᶜ ∈ 𝓝 q := by
    refine IsOpen.mem_nhds ?_ fun ⟨c, hc, hqc⟩ => disjoint_left.1 (M.disjoint_boundary c hc) hqc hqb
    rw [isOpen_compl_iff, sUnion_eq_biUnion]
    refine M.finite_curves.isClosed_biUnion fun c hc => ?_
    obtain ⟨γ, hγ, rfl⟩ := M.isSimpleClosedCurve c hc
    exact (isCompact_range hγ.continuous).isClosed
  -- the interior points near `q` lie in one piece
  obtain ⟨W, hW, s, hs, hsO, hWs⟩ := exists_nhds_boundary (I := I) hO
  have hsr : s ⊆ (I.boundary S ∪ ⋃₀ M.curves)ᶜ := fun x hx h => h.elim (hsO hx).2 (hsO hx).1
  have hqs : q ∈ closure s := mem_closure_iff_nhds.2 fun V hV => by
    obtain ⟨x, hx, hxV⟩ := (I.dense_interior (M := S)).inter_nhds_nonempty (Filter.inter_mem hV hW)
    exact ⟨x, hxV.1, hWs ⟨ModelWithCorners.compl_boundary (I := I) (M := S) ▸ hx, hxV.2⟩⟩
  obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨q, hqs⟩
  have hsU := hs.subset_connectedComponentIn hx hsr
  have hqU : q ∉ connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x := fun h =>
    connectedComponentIn_subset _ _ h (.inl hqb)
  rcases M.exists_chart x (hsr hx) with
    ⟨R, a, _, _, φ, ⟨ha, -, v, hv, hv', rfl, -⟩, hφ, hxφ, he, -⟩ | ⟨hT, -⟩
  · obtain ⟨y, -, hy⟩ := hφ.2.2.1
    rw [hy] at hxφ
    rw [← connectedComponentIn_eq hxφ, ← hy] at hsU hqU
    obtain ⟨z, hz, rfl⟩ := closure_minimal (hsU.trans (image_mono
      (BordismPresentation.openHoledDisc_subset R a))) ((BordismPresentation.isCompact_holedDisc R
        a).image_of_continuousOn hφ.1).isClosed hqs
    have hz' := (isCutSystem M).mem_vertices ((norm_nonneg v).trans hv.le) hφ hz
      (fun h => hqU (mem_image_of_mem φ h)) (.inr hq)
    refine ⟨_, (he.superset (mem_image_of_mem _ (mem_image_of_mem _ hz'))).1, subset_antisymm ?_
      (singleton_subset_iff.2 ⟨mem_image_of_mem φ (right_mem_segment ℝ v z), .inl hqb⟩)⟩
    rintro _ ⟨⟨w, hw, rfl⟩, hwb⟩
    by_contra hne
    exact subset_region hφ.2.2.1 (mem_image_of_mem φ (segment_sdiff_subset ha hv hv' hz' ⟨hw,
      fun h => hne (congrArg φ h)⟩)) hwb
  · have := hT.compactSpace
    exact absurd (closure_minimal hsU (isCompact_iff_compactSpace.2 this).isClosed hqs) hqU

/-- A cut which an A-move exchanges: a chart of a sphere with four holes draws the edges in the
closed lower half, and the distinguished ones end at the cut. -/
theorem cut_of_isDrawnBelow {M : Marking X} {φ : ℂ → S} {b : ℝ} (hb : b = -1 ∨ b = 1)
    (h : IsDrawnBelow M 4 {-2, 0, 2} {sphere (b : ℂ) 2} {s | b - 2 * Complex.I ∈ s} φ) :
    IsPieceChart X (M.curves \ {φ '' sphere (b : ℂ) 2}) (M.points ∪ X.markedPoints) 4 {-2, 0, 2} φ ∧
      φ '' sphere (b : ℂ) 2 ∈ M.curves ∧ φ (b - 2 * Complex.I) ∈ M.points ∧
      (∀ A ∈ M.edges, Disjoint A (φ '' (openHoledDisc 4 {-2, 0, 2} ∩ {z | 0 < z.im}))) ∧
      ∀ A ∈ seamsIn M.distinguished (φ '' openHoledDisc 4 {-2, 0, 2}),
        φ (b - 2 * Complex.I) ∈ A := by
  have hp := h.mem_points (w := 7 / 2) (by simp [mem_sphere_iff_norm])
    (mem_openHoledDisc_iff.2 ⟨by norm_num, by simp; norm_num⟩) (by
      rw [mem_sphere_iff_norm]
      rcases hb with rfl | rfl <;> norm_num)
  obtain ⟨-, hφ, -, hc, he⟩ := h
  rw [image_singleton] at hc
  refine ⟨?_, (hc.superset rfl).1, hp, fun A hA => disjoint_left.2 ?_, fun A hA => ?_⟩
  · convert hφ using 1
    rw [← hc]
    ext d
    simp +contextual
  · rintro _ hzA ⟨z, ⟨hz, hzi⟩, rfl⟩
    obtain ⟨s, hs, -, rfl, -⟩ := he A ⟨hA, _, hzA, mem_image_of_mem φ hz⟩
    obtain ⟨w, hw, e⟩ := hzA
    obtain rfl := hφ.2.1 (mem_open_of_apply_mem hφ (hs hw).1 (e ▸ mem_image_of_mem φ hz)) hz e
    exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le hzi (hs hw).2)
  · obtain ⟨s, -, -, rfl, hs⟩ := he A ⟨M.distinguished_subset hA.1, hA.2⟩
    exact mem_image_of_mem φ (hs.1 hA.1)

/-- **In a sphere with four holes an A-move exchanges two cuts**, drawn in a chart which covers the
surface. -/
theorem exists_isAMove_fourHoles (X : ESurface I S) (hS : IsOfType S 0 4 0) :
    ∃ (φ : ℂ → S) (M N : Marking X), IsPieceChart X ∅ X.markedPoints 4 {-2, 0, 2} φ ∧
      BijOn φ (holedDisc 4 {-2, 0, 2}) univ ∧ IsMaximal M ∧ IsMaximal N ∧
      M.curves = {φ '' sphere (-1) 2} ∧ N.curves = {φ '' sphere 1 2} ∧ IsAMove M N := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  have := X.t2Space
  have hab := (isRoundCut_four (b := 1) (Or.inr rfl)).1
  obtain ⟨φ, hφ, hb, hint⟩ := exists_isPieceChart X (R := 4) (a := {-2, 0, 2}) four_pos
    (fun z hz => (hab.hole z hz).2) (fun z hz w hw h => dist_eq_norm z w ▸ hab.disjoint hz hw h)
    (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [Complex.conj_ofNat]) (by
      rwa [show ({-2, 0, 2} : Finset ℂ).card + 1 = 4 by
        rw [Finset.card_insert_of_notMem (by simp; norm_num), Finset.card_pair (by norm_num)]])
  obtain ⟨M, N, hM, hN, hMc, -, hNc, -, h⟩ := exists_isAMove (C := ∅) (P := ∅)
    (φ := φ) ⟨finite_empty, by simp, pairwise_empty _, by simp, by simp, by simp⟩
    (by rwa [empty_union]) (fun _ => ∅) (fun _ => ∅) fun U hU hne => absurd
      (((isCutComponent_empty_iff X hS).1 hU).trans hint.symm) hne
  exact ⟨φ, M, N, hφ, hb, hM, hN, by simpa using hMc, by simpa using hNc, h⟩

end FurtherTheorems.MaximalMarkings
