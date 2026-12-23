/-
The straight foams of a subdivision inside a disc.
-/
import Canon.Lemmas.FloerLinks.SmallMove.SubdivisionBack
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces

/-!
# Straight foams of subdivisions and a disc

The straight foams to and from a subdivision of a web that is clear of a strictly convex disc are
walls outside the disc, and what they have inside depends only on the segments of the two webs
there, since a piece inside lies on a segment inside.

## Main results

* `FloerLinks.InnerMoves.isWallsOutside_straight`: both foams are walls outside.
* `FloerLinks.InnerMoves.localPieces_straight_congr`: their pieces inside.
-/

open Set GlFoam FoamCat

namespace FloerLinks.InnerMoves

set_option maxSynthPendingDepth 3

variable {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
  {parent₁ : Fin Δ'.numEdges → Fin Δ.numEdges}

/-- A piece with both ends in a strictly convex disc lies on a segment with both ends there. -/
theorem parent_mem_of_mem (h : IsSubdivision Γ Γ' parent) (hU : StrictConvex ℝ U)
    (hΓ : IsClearOutside U Γ) {f : Fin Γ'.numEdges} (ht : Γ'.tail f ∈ U) (hh : Γ'.head f ∈ U) :
    Γ.tail (parent f) ∈ U ∧ Γ.head (parent f) ∈ U := by
  refine (hΓ (parent f)).resolve_right fun hout => ?_
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) (Γ'.tail f) (Γ'.head f)
  exact eq_empty_iff_forall_notMem.1 hout.1 _
    ⟨h.segment_subset f (openSegment_subset_segment ℝ _ _ hm),
      hU.openSegment_subset ht hh (Γ'.tail_ne_head f) hm⟩

/-- A piece lies on no other segment. -/
theorem parent_eq_of_mem (h : IsSubdivision Γ Γ' parent) {f : Fin Γ'.numEdges}
    {e : Fin Γ.numEdges} (ht : Γ'.tail f ∈ segment ℝ (Γ.tail e) (Γ.head e))
    (hh : Γ'.head f ∈ segment ℝ (Γ.tail e) (Γ.head e)) : parent f = e := by
  by_contra hne
  have hm := midpoint_mem_segment (𝕜 := ℝ) (Γ'.tail f) (Γ'.head f)
  obtain ⟨-, h₀⟩ := Γ.meet _ _ hne ⟨h.tail_mem f, ht⟩
  obtain ⟨-, h₁⟩ := Γ.meet _ _ hne ⟨h.head_mem f, hh⟩
  obtain ⟨-, h₂⟩ := Γ.meet _ _ hne
    ⟨h.segment_subset f hm, (convex_segment _ _).segment_subset ht hh hm⟩
  have hd := Γ'.tail_ne_head f
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> first
    | exact hd (h₀.trans h₁.symm)
    | exact hd ((midpoint_eq_left_iff (R := ℝ)).1 (h₂.trans h₀.symm))
    | exact hd ((midpoint_eq_right_iff (R := ℝ)).1 (h₂.trans h₁.symm))

/-- A triangle of a straight foam lies over one segment of the web that is subdivided. -/
theorem exists_segment_cell (h : IsSubdivision Γ Γ' parent) (rev : Bool)
    (t : Fin (subdivisionSize Γ Γ')) : ∃ e, ∀ k,
      (subdivisionVertex Γ Γ' parent rev t k).1 ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
  have hm : ∀ e, (2⁻¹ : ℝ) • Γ.tail e + (2⁻¹ : ℝ) • Γ.head e ∈
      segment ℝ (Γ.tail e) (Γ.head e) := fun e =>
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm' : ∀ f, (2⁻¹ : ℝ) • Γ'.tail f + (2⁻¹ : ℝ) • Γ'.head f ∈
      segment ℝ (Γ.tail (parent f)) (Γ.head (parent f)) := fun f =>
    h.segment_subset f ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  rw [subdivisionVertex_cell]
  rcases u with ⟨e, l⟩ | ⟨f, l⟩ | ⟨e, l⟩ | f
  on_goal 2 => refine ⟨parent f, fun k => ?_⟩
  on_goal 4 => refine ⟨parent f, fun k => ?_⟩
  on_goal 1 => refine ⟨e, fun k => ?_⟩
  on_goal 3 => refine ⟨e, fun k => ?_⟩
  all_goals fin_cases k <;> try (fin_cases l)
  all_goals
    cases rev <;> simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, left_mem_segment, right_mem_segment, hm, hm', h.tail_mem, h.head_mem]

/-- **The straight foams are walls outside.** -/
theorem isWallsOutside_straight (h : IsSubdivision Γ Γ' parent) (hU : StrictConvex ℝ U)
    (hΓ : IsClearOutside U Γ) :
    IsWallsOutside U h.downFoam ∧ IsWallsOutside U h.upFoam := by
  have key : ∀ (rev : Bool) (t : Fin (subdivisionSize Γ Γ')),
      (∃ i, (subdivisionVertex Γ Γ' parent rev t i).1 ∉ U) →
      convexHull ℝ (range (subdivisionVertex Γ Γ' parent rev t)) ⊆
        ((⋃ s ∈ outerSegments U Γ, segment ℝ s.1 s.2) \ interior U) ×ˢ Icc (0 : ℝ) 1 := by
    rintro rev t ⟨i, hi⟩
    obtain ⟨e, he⟩ := exists_segment_cell h rev t
    have hout : ¬(Γ.tail e ∈ U ∧ Γ.head e ∈ U) := fun hin =>
      hi (hU.convex.segment_subset hin.1 hin.2 (he i))
    refine (convexHull_min (t := segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1) ?_
      ((convex_segment _ _).prod (convex_Icc _ _))).trans (prod_mono (fun x hx => ?_) subset_rfl)
    · rintro _ ⟨k, rfl⟩
      exact ⟨he k, subdivision_mem_slab (Γ := Γ) (Γ' := Γ') (parent := parent) (rev := rev) _
        (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩)⟩
    · exact ⟨mem_iUnion₂.2 ⟨_, ⟨e, not_and_or.1 hout, rfl⟩, hx⟩, fun hx' =>
        eq_empty_iff_forall_notMem.1 ((hΓ e).resolve_left hout).1 x ⟨hx, hx'⟩⟩
  refine ⟨⟨key false, ?_⟩, ⟨fun t ht => (key true t ht).trans (prod_mono ?_ subset_rfl), ?_⟩⟩
  · rw [FloerLinks.foamSupport_downFoam h]
    exact prod_mono sdiff_subset subset_rfl
  · rintro x ⟨hx, hx'⟩
    obtain ⟨_, ⟨e, he, rfl⟩, hxe⟩ := mem_iUnion₂.1 hx
    obtain ⟨f, rfl, hxf⟩ := exists_piece_mem_segment h hxe
    refine ⟨mem_iUnion₂.2 ⟨_, ⟨f, ?_, rfl⟩, hxf⟩, hx'⟩
    refine not_and_or.1 fun hin => not_and_or.2 he ?_
    exact parent_mem_of_mem h hU hΓ hin.1 hin.2
  · rw [FloerLinks.foamSupport_upFoam h, webSupport_subdivision h]
    exact prod_mono sdiff_subset subset_rfl

/-- A triangle over the disc recurs in the straight foam of every subdivision with these segments
inside. -/
theorem exists_cell_congr (h₁ : IsSubdivision Δ Δ' parent₁) (h : IsSubdivision Γ Γ' parent)
    (hU : StrictConvex ℝ U) (hΓ : IsClearOutside U Γ) (hΓ' : IsClearOutside U Γ')
    (hsub : innerSegments U Γ ⊆ innerSegments U Δ)
    (hsub' : innerSegments U Γ' ⊆ innerSegments U Δ') (rev : Bool)
    (t : Fin (subdivisionSize Γ Γ'))
    (hall : ∀ i, (subdivisionVertex Γ Γ' parent rev t i).1 ∈ U) :
    ∃ t₁, subdivisionVertex Δ Δ' parent₁ rev t₁ = subdivisionVertex Γ Γ' parent rev t ∧
      subdivisionLabel Δ Δ' t₁ = subdivisionLabel Γ Γ' t := by
  have inner : ∀ {Θ Ξ : PlaneWeb}, IsClearOutside U Θ → innerSegments U Θ ⊆ innerSegments U Ξ →
      ∀ e, Θ.segmentMiddle e ∈ U → (Θ.tail e ∈ U ∨ Θ.head e ∈ U) → ∃ g,
        Ξ.tail g = Θ.tail e ∧ Ξ.head g = Θ.head e ∧ Ξ.thickness g = Θ.thickness e := by
    intro Θ Ξ hΘ hs e hm he
    obtain ⟨ht, hh⟩ := (hΘ e).resolve_right fun hout => hout.2.elim
      (fun q => q (by simpa [PlaneWeb.segmentMiddle] using hm))
      fun q => he.elim q.1 q.2
    obtain ⟨g, -, -, hg⟩ := hs ⟨e, ht, hh, rfl⟩
    simp only [Prod.mk.injEq] at hg
    exact ⟨g, hg.1.symm, hg.2.1.symm, hg.2.2.symm⟩
  obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  rw [subdivisionVertex_cell] at hall
  have h0 := hall 0
  have h2 := hall 2
  rcases u with ⟨e, l⟩ | ⟨f, l⟩ | ⟨e, l⟩ | f
  · obtain ⟨g, g₁, g₂, g₃⟩ := inner hΓ hsub e h2 (by
      fin_cases l <;> cases rev <;> simp [rimTail, fanStart, fanFinish] at h0 <;> simp [h0])
    refine ⟨subdivisionCell Δ Δ' (.inl (g, l)), ?_⟩
    rw [subdivisionVertex_cell, subdivisionVertex_cell]
    simp [subdivisionLabel, cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, g₁, g₂, g₃]
  · obtain ⟨g, g₁, g₂, g₃⟩ := inner hΓ' hsub' f h2 (by
      fin_cases l <;> cases rev <;> simp [rimTail, fanStart, fanFinish] at h0 <;> simp [h0])
    refine ⟨subdivisionCell Δ Δ' (.inr (.inl (g, l))), ?_⟩
    rw [subdivisionVertex_cell, subdivisionVertex_cell]
    simp [subdivisionLabel, cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, g₁, g₂, g₃]
  · obtain ⟨g, g₁, g₂, g₃⟩ := inner hΓ hsub e h2 (by
      fin_cases l <;> cases rev <;> simp [rimTail, fanStart, fanFinish] at h0 <;> simp [h0])
    refine ⟨subdivisionCell Δ Δ' (.inr (.inr (.inl (g, l)))), ?_⟩
    rw [subdivisionVertex_cell, subdivisionVertex_cell]
    simp [subdivisionLabel, cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, g₁, g₂, g₃]
  · have h1 := hall 1
    have hboth : Γ'.tail f ∈ U ∧ Γ'.head f ∈ U := by
      cases rev <;> simp [rimTail, rimHead, fanStart, fanFinish] at h0 h1 <;> simp [h0, h1]
    obtain ⟨ht, hh⟩ := parent_mem_of_mem h hU hΓ hboth.1 hboth.2
    obtain ⟨g, -, -, hg⟩ := hsub ⟨_, ht, hh, rfl⟩
    obtain ⟨f₁, -, -, hf⟩ := hsub' ⟨f, hboth.1, hboth.2, rfl⟩
    simp only [Prod.mk.injEq] at hg hf
    obtain ⟨g₁, g₂, -⟩ := hg
    obtain ⟨k₁, k₂, k₃⟩ := hf
    have hp : parent₁ f₁ = g := parent_eq_of_mem h₁
      (by rw [← k₁, ← g₁, ← g₂]; exact h.tail_mem f)
      (by rw [← k₂, ← g₁, ← g₂]; exact h.head_mem f)
    refine ⟨subdivisionCell Δ Δ' (.inr (.inr (.inr f₁))), ?_⟩
    rw [subdivisionVertex_cell, subdivisionVertex_cell]
    simp [subdivisionLabel, cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, hp, ← g₁, ← g₂, ← k₁, ← k₂, ← k₃]

/-- The pieces inside of the straight foams are among those of a subdivision with these segments
inside. -/
theorem localPieces_straight_subset (h₁ : IsSubdivision Δ Δ' parent₁)
    (h : IsSubdivision Γ Γ' parent) (hU : StrictConvex ℝ U) (hΓ : IsClearOutside U Γ)
    (hΓ' : IsClearOutside U Γ') (hsub : innerSegments U Γ ⊆ innerSegments U Δ)
    (hsub' : innerSegments U Γ' ⊆ innerSegments U Δ') :
    localPieces U h.downFoam ⊆ localPieces U h₁.downFoam ∧
      localPieces U h.upFoam ⊆ localPieces U h₁.upFoam := by
  constructor
  · rintro q ⟨t, r, hall, hq, hl⟩
    obtain ⟨t₁, hv, hlab⟩ := exists_cell_congr h₁ h hU hΓ hΓ' hsub hsub' false t hall
    have ev : h₁.downFoam.vertex t₁ = h.downFoam.vertex t := hv
    exact ⟨t₁, r, by rwa [ev], by rwa [ev], hl.trans hlab.symm⟩
  · rintro q ⟨t, r, hall, hq, hl⟩
    obtain ⟨t₁, hv, hlab⟩ := exists_cell_congr h₁ h hU hΓ hΓ' hsub hsub' true t hall
    have ev : h₁.upFoam.vertex t₁ = h.upFoam.vertex t := hv
    exact ⟨t₁, r, by rwa [ev], by rwa [ev], hl.trans hlab.symm⟩

/-- **The pieces inside depend only on the segments inside.** -/
theorem localPieces_straight_congr (h₁ : IsSubdivision Δ Δ' parent₁)
    (h : IsSubdivision Γ Γ' parent) (hU : StrictConvex ℝ U) (hΓ : IsClearOutside U Γ)
    (hΓ' : IsClearOutside U Γ') (hΔ : IsClearOutside U Δ) (hΔ' : IsClearOutside U Δ')
    (heq : innerSegments U Γ = innerSegments U Δ)
    (heq' : innerSegments U Γ' = innerSegments U Δ') :
    localPieces U h.downFoam = localPieces U h₁.downFoam ∧
      localPieces U h.upFoam = localPieces U h₁.upFoam :=
  have h₀ := localPieces_straight_subset h₁ h hU hΓ hΓ' heq.le heq'.le
  have h₂ := localPieces_straight_subset h h₁ hU hΔ hΔ' heq.ge heq'.ge
  ⟨h₀.1.antisymm h₂.1, h₀.2.antisymm h₂.2⟩

end FloerLinks.InnerMoves
