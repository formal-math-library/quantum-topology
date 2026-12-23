/-
Straight foams between webs that have the same segments.
-/
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Webs with the same segments

Two webs with the same segments, numbered in two ways, are subdivisions of each other that cut
nothing.  The straight foam between them is walls outside every disc that the webs are clear of,
and what it has inside depends only on the segments inside.

* `FoamCat.exists_renaming`: the subdivision.
* `FoamCat.exists_renaming_resolution`: for resolutions of diagrams that agree outside a disc.
* `FoamCat.foamMap_renaming_symm`: a foam whose map undoes the straight foam.
* `FoamCat.isWallsOutside_downFoam`, `FoamCat.localPieces_downFoam_congr`: the straight foam.
-/

namespace FoamCat

open GlFoam

variable {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- A segment of a web is known from its ends. -/
theorem edge_eq_of_ends {e f : Fin Γ.numEdges} (ht : Γ.tail e = Γ.tail f)
    (hh : Γ.head e = Γ.head f) : e = f :=
  Γ.segmentMiddle_injective (by simp only [PlaneWeb.segmentMiddle, ht, hh])

/-- **A web with the same segments is a subdivision that cuts nothing.** -/
theorem exists_renaming
    (h : ∀ e', ∃ e, Γ'.tail e' = Γ.tail e ∧ Γ'.head e' = Γ.head e ∧
      Γ'.thickness e' = Γ.thickness e)
    (h' : ∀ e, ∃ e', Γ'.tail e' = Γ.tail e ∧ Γ'.head e' = Γ.head e) :
    ∃ parent, IsSubdivision Γ Γ' parent ∧
      ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e') := by
  choose parent ht hh hl using h
  have key : ∀ e, ∃ e', parent e' = e ∧ Γ'.tail e' = Γ.tail e ∧ Γ'.head e' = Γ.head e := fun e => by
    obtain ⟨e', et, eh⟩ := h' e
    exact ⟨e', edge_eq_of_ends ((ht e').symm.trans et) ((hh e').symm.trans eh), et, eh⟩
  exact ⟨parent, ⟨fun e' => by rw [ht e']; exact left_mem_segment ℝ _ _,
    fun e' => by rw [hh e']; exact right_mem_segment ℝ _ _,
    fun e' => ⟨1, one_pos, by rw [ht e', hh e', one_smul]⟩, hl,
    fun e => (key e).imp fun _ q => ⟨q.1, q.2.1⟩,
    fun e => (key e).imp fun _ q => ⟨q.1, q.2.2⟩⟩, fun e' => ⟨ht e', hh e'⟩⟩

/-- A segment leaving the disc of a resolution is, with its thickness, a segment of the resolution
with equal choices outside of a diagram that agrees outside. -/
theorem exists_outer_segment {D E : DrawnDiagram} {m : ℕ} (hA : AgreeOutside D E U m)
    {r : D.State} {s : E.State} (hr : SameOuter D E m r s) (i : Fin (D.resolution r).numEdges)
    (hi : (D.resolution r).tail i ∉ U ∨ (D.resolution r).head i ∉ U) :
    ∃ j, (E.resolution s).tail j = (D.resolution r).tail i ∧
      (E.resolution s).head j = (D.resolution r).head i ∧
      (E.resolution s).thickness j = (D.resolution r).thickness i := by
  have key : ∀ x : D.Piece, (D.pieceTail x ∉ U ∨ D.pieceHead x ∉ U) → D.pieceThickness r x ≠ 0 →
      ∃ y, E.pieceTail y = D.pieceTail x ∧ E.pieceHead y = D.pieceHead x ∧
        E.pieceThickness s y = D.pieceThickness r x := by
    obtain ⟨hU, -, -, hDu, hEu, hD, hE, -, hcross⟩ := id hA
    rintro (e | ⟨c, k⟩) hx hne
    · have hp := D.isPlain_of_present r hne
      obtain ⟨f, hf, ft, fh⟩ := hA.exists_not_inDisc (e := e)
        fun hin => hx.elim (fun q => q hin.1) fun q => q hin.2
      have hq : E.IsPlain f := fun d => by
        by_cases hd : (d : ℕ) < m
        · obtain ⟨q₁, -, q₃, -⟩ := hcross ⟨d, hd.trans_le hD.1⟩ d rfl hd
          exact ⟨fun q => (hp _).1 (D.tail_injective (by rw [q₁, q, ft])),
            fun q => (hp _).2 (D.tail_injective (by rw [q₃, q, ft]))⟩
        · obtain ⟨ho, hu⟩ := hE.2.2.2 d (not_lt.1 hd)
          exact ⟨fun q => hf (q ▸ ho), fun q => hf (q ▸ hu)⟩
      exact ⟨.inl f, ft.symm, fh.symm, by
        simp [DrawnDiagram.pieceThickness, hp, hq, hDu e, hEu f]⟩
    · have hc : (c : ℕ) < m := by
        by_contra hge
        obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hD.2.2.2 c (not_lt.1 hge)
        have hsub : convexHull ℝ (corners D c) ⊆ U := convexHull_min (by
          rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU.convex
        exact hx.elim (fun q => q (hsub (D.node_mem_hull c _))) fun q =>
          q (hsub (D.node_mem_hull c _))
      obtain ⟨q₁, q₂, q₃, q₄⟩ := hcross c ⟨c, hc.trans_le hE.1⟩ rfl hc
      obtain ⟨hn, -⟩ := node_congr q₁ q₂ q₃ q₄
      refine ⟨.inr (⟨c, hc.trans_le hE.1⟩, k), ?_, ?_, ?_⟩
      · show E.node _ _ = D.node c _
        rw [hn]
      · show E.node _ _ = D.node c _
        rw [hn]
      · rw [pieceThickness_ladder hEu, pieceThickness_ladder hDu,
          hr c ⟨c, hc.trans_le hE.1⟩ rfl hc]
  obtain ⟨y, yt, yh, yl⟩ := key (D.pieceAt r i) hi (D.pieceThickness_pieceAt r i)
  obtain ⟨j, jt, jh, jl⟩ := ResolutionPieces.exists_segment E s y
    (yl ▸ D.pieceThickness_pieceAt r i)
  exact ⟨j, jt.trans yt, jh.trans yh, jl.trans yl⟩

/-- **Resolutions with the same segments inside** of diagrams that agree outside, with equal choices
there, are subdivisions of each other that cut nothing. -/
theorem exists_renaming_resolution {D E : DrawnDiagram} {m : ℕ} (hA : AgreeOutside D E U m)
    {r : D.State} {s : E.State} (hr : SameOuter D E m r s)
    (hin : innerSegments U (D.resolution r) = innerSegments U (E.resolution s)) :
    ∃ parent, IsSubdivision (D.resolution r) (E.resolution s) parent ∧
      ∀ e', (E.resolution s).tail e' = (D.resolution r).tail (parent e') ∧
        (E.resolution s).head e' = (D.resolution r).head (parent e') := by
  have hr' : SameOuter E D m s r := fun c c' e hc => (hr c' c e.symm (e ▸ hc)).symm
  have inner : ∀ {Γ Γ' : PlaneWeb}, innerSegments U Γ = innerSegments U Γ' → ∀ e,
      Γ.tail e ∈ U → Γ.head e ∈ U → ∃ e', Γ'.tail e' = Γ.tail e ∧ Γ'.head e' = Γ.head e ∧
        Γ'.thickness e' = Γ.thickness e := fun {Γ Γ'} h e ht hh => by
    obtain ⟨e', -, -, he⟩ : (Γ.tail e, Γ.head e, Γ.thickness e) ∈ innerSegments U Γ' :=
      h ▸ ⟨e, ht, hh, rfl⟩
    obtain ⟨q₁, q₂, q₃⟩ : Γ.tail e = Γ'.tail e' ∧ Γ.head e = Γ'.head e' ∧
        Γ.thickness e = Γ'.thickness e' := by simpa [Prod.ext_iff] using he
    exact ⟨e', q₁.symm, q₂.symm, q₃.symm⟩
  refine exists_renaming (fun e' => ?_) fun e => ?_
  · by_cases h : (E.resolution s).tail e' ∈ U ∧ (E.resolution s).head e' ∈ U
    · obtain ⟨e, q₁, q₂, q₃⟩ := inner hin.symm e' h.1 h.2
      exact ⟨e, q₁.symm, q₂.symm, q₃.symm⟩
    · obtain ⟨e, q₁, q₂, q₃⟩ := exists_outer_segment hA.symm hr' e' (not_and_or.1 h)
      exact ⟨e, q₁.symm, q₂.symm, q₃.symm⟩
  · by_cases h : (D.resolution r).tail e ∈ U ∧ (D.resolution r).head e ∈ U
    · exact (inner hin e h.1 h.2).imp fun _ q => ⟨q.1, q.2.1⟩
    · exact (exists_outer_segment hA hr e (not_and_or.1 h)).imp fun _ q => ⟨q.1, q.2.1⟩

set_option maxSynthPendingDepth 3 in
/-- **There and back and there again undoes the straight foam.** -/
theorem foamMap_renaming_symm (N : ℕ) {k : Type} [CommRing k]
    {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent)
    (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e'))
    {parent' : Fin Γ.numEdges → Fin Γ'.numEdges} (h' : IsSubdivision Γ' Γ parent')
    (hends' : ∀ e, Γ.tail e = Γ'.tail (parent' e) ∧ Γ.head e = Γ'.head (parent' e)) :
    StateSpace.foamMap N k ((h'.downFoam.stack h.downFoam).stack h'.downFoam) =
      (h.stateSpaceEquiv (N := N) (k := k)).symm.toLinearMap := by
  refine LinearMap.ext fun x => ((LinearEquiv.symm_apply_eq _).2 ?_).symm
  rw [foamMap_stack, foamMap_stack]
  refine ((h'.carriesColourings_down (N := N)).foamMap_back_sq (h.carriesColourings_down (N := N))
    (fun γ _ => funext fun e' => congrArg γ (edge_eq_of_ends ?_ ?_)) x).symm
  · rw [← (hends' (parent e')).1, ← (hends e').1]
  · rw [← (hends' (parent e')).2, ← (hends e').2]

section Straight

variable {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent)
  (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e'))
include hends

/-- A triangle of the straight foam lies over one segment and has its middle and an end. -/
theorem exists_segment_downFoam (t : Fin h.downFoam.numTriangles) : ∃ e,
    (∀ i, (h.downFoam.vertex t i).1 ∈ segment ℝ (Γ.tail e) (Γ.head e)) ∧
      (h.downFoam.vertex t 2).1 = (1 / 2 : ℝ) • (Γ.tail e + Γ.head e) ∧
      ((h.downFoam.vertex t 0).1 = Γ.tail e ∨ (h.downFoam.vertex t 0).1 = Γ.head e) := by
  obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  have hm : ∀ e, (2⁻¹ : ℝ) • Γ.tail e + (2⁻¹ : ℝ) • Γ.head e ∈
      segment ℝ (Γ.tail e) (Γ.head e) := fun e =>
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hv : h.downFoam.vertex (subdivisionCell Γ Γ' u) =
      ![rimTail Γ Γ' false u, rimHead Γ Γ' false u, fanApex Γ Γ' false (cellFan Γ Γ' parent u)] :=
    subdivisionVertex_cell (parent := parent) (rev := false) u
  rw [hv]
  rcases u with ⟨e, l⟩ | ⟨e', l⟩ | ⟨e, l⟩ | e'
  on_goal 2 => refine ⟨parent e', fun i => ?_, ?_, ?_⟩
  on_goal 6 => refine ⟨parent e', fun i => ?_, ?_, ?_⟩
  on_goal 1 => refine ⟨e, fun i => ?_, ?_, ?_⟩
  on_goal 7 => refine ⟨e, fun i => ?_, ?_, ?_⟩
  all_goals try fin_cases i
  all_goals try fin_cases l
  all_goals
    simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish, PlaneWeb.segmentMiddle,
      hends, left_mem_segment, right_mem_segment, hm]

variable (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ)
include hU hΓ

/-- A triangle lies over the disc exactly if its segment does. -/
theorem exists_segment_downFoam_iff (t : Fin h.downFoam.numTriangles) : ∃ e,
    (∀ i, (h.downFoam.vertex t i).1 ∈ segment ℝ (Γ.tail e) (Γ.head e)) ∧
      (h.downFoam.vertex t 2).1 = Γ.segmentMiddle e ∧
      ((∀ i, (h.downFoam.vertex t i).1 ∈ U) ↔ Γ.tail e ∈ U ∧ Γ.head e ∈ U) := by
  obtain ⟨e, hseg, hmid, hend⟩ := exists_segment_downFoam h hends t
  refine ⟨e, hseg, hmid.trans (by simp [PlaneWeb.segmentMiddle]), fun hall => ?_,
    fun hin i => hU.segment_subset hin.1 hin.2 (hseg i)⟩
  rcases hΓ e with hin | ⟨-, hm | ⟨ha, hb⟩⟩
  · exact hin
  · exact absurd (hmid ▸ hall 2) hm
  · rcases hend with q | q
    exacts [absurd (q ▸ hall 0) ha, absurd (q ▸ hall 0) hb]

/-- **The straight foam is walls outside.** -/
theorem isWallsOutside_downFoam : IsWallsOutside U h.downFoam := by
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨e, hseg, -, hiff⟩ := exists_segment_downFoam_iff h hends hU hΓ t
    have hout : ¬(Γ.tail e ∈ U ∧ Γ.head e ∈ U) := fun hin => ht.elim fun i hi => hi (hiff.2 hin i)
    have hclear := ((hΓ e).resolve_left hout).1
    refine (convexHull_min (t := segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Set.Icc (0 : ℝ) 1) ?_
      ((convex_segment _ _).prod (convex_Icc _ _))).trans (Set.prod_mono (fun x hx => ?_) subset_rfl)
    · rintro _ ⟨i, rfl⟩
      exact ⟨hseg i, h.downFoam.mem_slab _ (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩)⟩
    · exact ⟨Set.mem_iUnion₂.2 ⟨_, ⟨e, not_and_or.1 hout, rfl⟩, hx⟩,
        fun hi => Set.eq_empty_iff_forall_notMem.1 hclear x ⟨hx, hi⟩⟩
  · rw [foamSupport_downFoam_renaming h hends]
    exact Set.prod_mono Set.sdiff_subset subset_rfl

variable {parent₁ : Fin Δ'.numEdges → Fin Δ.numEdges} (h₁ : IsSubdivision Δ Δ' parent₁)
  (hends₁ : ∀ e', Δ'.tail e' = Δ.tail (parent₁ e') ∧ Δ'.head e' = Δ.head (parent₁ e'))
include hends₁

/-- The pieces of the straight foam are among those of another with the same segments inside. -/
theorem localPieces_downFoam_subset (hsub : innerSegments U Γ ⊆ innerSegments U Δ) :
    localPieces U h.downFoam ⊆ localPieces U h₁.downFoam := by
  rintro p ⟨t, r, hall, hp, hl⟩
  obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  have hv : h.downFoam.vertex (subdivisionCell Γ Γ' u) =
      ![rimTail Γ Γ' false u, rimHead Γ Γ' false u, fanApex Γ Γ' false (cellFan Γ Γ' parent u)] :=
    subdivisionVertex_cell (parent := parent) (rev := false) u
  suffices hs : ∃ u₁, ![rimTail Δ Δ' false u₁, rimHead Δ Δ' false u₁,
      fanApex Δ Δ' false (cellFan Δ Δ' parent₁ u₁)] =
        h.downFoam.vertex (subdivisionCell Γ Γ' u) ∧
      subdivisionLabel Δ Δ' (subdivisionCell Δ Δ' u₁) =
        subdivisionLabel Γ Γ' (subdivisionCell Γ Γ' u) by
    obtain ⟨u₁, hvu, hlu⟩ := hs
    have ev : h₁.downFoam.vertex (subdivisionCell Δ Δ' u₁) =
        h.downFoam.vertex (subdivisionCell Γ Γ' u) :=
      (subdivisionVertex_cell (parent := parent₁) (rev := false) u₁).trans hvu
    refine ⟨subdivisionCell Δ Δ' u₁, r, by rwa [ev], by rwa [ev], hl.trans ?_⟩
    exact hlu.symm
  have mem : ∀ {e}, Γ.tail e ∈ U → Γ.head e ∈ U → ∃ f f', parent₁ f' = f ∧
      Δ.tail f = Γ.tail e ∧ Δ.head f = Γ.head e ∧ Δ.thickness f = Γ.thickness e ∧
      Δ'.tail f' = Γ.tail e ∧ Δ'.head f' = Γ.head e ∧ Δ'.thickness f' = Γ.thickness e := by
    intro e ht hh
    obtain ⟨f, -, -, he⟩ := hsub ⟨e, ht, hh, rfl⟩
    obtain ⟨q₁, q₂, q₃⟩ : Γ.tail e = Δ.tail f ∧ Γ.head e = Δ.head f ∧
        Γ.thickness e = Δ.thickness f := by simpa [Prod.ext_iff] using he
    obtain ⟨f', hf', -⟩ := h₁.exists_first f
    exact ⟨f, f', hf', q₁.symm, q₂.symm, q₃.symm, by rw [(hends₁ f').1, hf', q₁],
      by rw [(hends₁ f').2, hf', q₂], by rw [h₁.thickness_eq, hf', q₃]⟩
  obtain ⟨e₀, -, hmid, hiff⟩ :=
    exists_segment_downFoam_iff h hends hU hΓ (subdivisionCell Γ Γ' u)
  have here : ∀ e, (fanApex Γ Γ' false (cellFan Γ Γ' parent u)).1 = Γ.segmentMiddle e →
      Γ.tail e ∈ U ∧ Γ.head e ∈ U := fun e he => by
    rw [hv] at hmid
    obtain rfl := Γ.segmentMiddle_injective (he.symm.trans hmid)
    exact hiff.1 hall
  rw [hv]
  rcases u with ⟨e, j⟩ | ⟨e', j⟩ | ⟨e, j⟩ | e'
  · obtain ⟨ht, hh⟩ := here e (by simp [cellFan, fanApex, PlaneWeb.segmentMiddle])
    obtain ⟨f, f', hf, ft, fh, fl, -⟩ := mem ht hh
    refine ⟨.inl (f, j), ?_, by simp [subdivisionLabel, fl]⟩
    fin_cases j <;> simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, ft, fh]
  · obtain ⟨ht, hh⟩ := here (parent e') (by
      simp [cellFan, fanApex, PlaneWeb.segmentMiddle, hends])
    obtain ⟨f, f', hf, ft, fh, fl, ft', fh', fl'⟩ := mem ht hh
    refine ⟨.inr (.inl (f', j)), ?_, by simp [subdivisionLabel, fl', h.thickness_eq]⟩
    fin_cases j <;> simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, ft', fh', hends]
  · obtain ⟨ht, hh⟩ := here e (by simp [cellFan, fanApex, PlaneWeb.segmentMiddle])
    obtain ⟨f, f', hf, ft, fh, fl, -⟩ := mem ht hh
    refine ⟨.inr (.inr (.inl (f, j))), ?_, by simp [subdivisionLabel, fl]⟩
    fin_cases j <;> simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, ft, fh]
  · obtain ⟨ht, hh⟩ := here (parent e') (by
      simp [cellFan, fanApex, PlaneWeb.segmentMiddle])
    obtain ⟨f, f', hf, ft, fh, fl, ft', fh', fl'⟩ := mem ht hh
    refine ⟨.inr (.inr (.inr f')), ?_, by simp [subdivisionLabel, fl', h.thickness_eq]⟩
    simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, ft', fh', hf, ft, fh, hends]

/-- **The piece of the straight foam depends only on the segments inside.** -/
theorem localPieces_downFoam_congr (hΔ : IsClearOutside U Δ)
    (heq : innerSegments U Γ = innerSegments U Δ) :
    localPieces U h.downFoam = localPieces U h₁.downFoam :=
  (localPieces_downFoam_subset h hends hU hΓ h₁ hends₁ heq.le).antisymm
    (localPieces_downFoam_subset h₁ hends₁ hU hΔ h hends heq.ge)

end Straight

end FoamCat
