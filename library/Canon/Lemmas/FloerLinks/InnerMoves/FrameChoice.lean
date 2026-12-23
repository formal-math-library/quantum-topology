/-
The frame round a shrunk tangle.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Frame
import Canon.Lemmas.FloerLinks.InnerMoves.Shrunk

/-!
# The frame round a shrunk tangle

When the tangles of two diagrams in a round disc are shrunk far enough about the centre, one band
round the centre frames both: the copies lie in it and the stubs leave it through the level sides.

## Main results

* `FloerLinks.InnerMoves.IsShrunk.cases_of_mem_specialPoints`: the special points.
* `FloerLinks.InnerMoves.IsShrunk.cases_of_mem_diagramSupport`: the points.
* `FloerLinks.InnerMoves.exists_frame_isShrunk`: the band and the ratio.
-/

open Set GlFoam FoamCat

namespace FloerLinks.InnerMoves

open SameLink

namespace IsShrunk

variable {U : Set (ℝ × ℝ)} {m : ℕ} {o : ℝ × ℝ} {r : ℝ} {D D' : DrawnDiagram}

/-- A special point of the shrunk diagram is one outside the disc or the copy of one in it. -/
theorem cases_of_mem_specialPoints (h : IsShrunk U m o r D D') (hr : r ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ specialPoints D') :
    (z ∈ specialPoints D ∧ z ∉ interior U) ∨
      ∃ v ∈ specialPoints D, v ∈ U ∧ AffineMap.homothety o r v = z := by
  obtain ⟨hconv, -, -, -, -, hfit, -, hout, hcross⟩ := h.agree
  rcases mem_specialPoints.1 hz with ⟨e, rfl⟩ | ⟨c', rfl⟩
  · by_cases he : InDisc D' U e
    · have hmem : (D'.tail e, D'.head e) ∈
          {x | ∃ e, InDisc D' U e ∧ x = (D'.tail e, D'.head e)} := ⟨e, he, rfl⟩
      rw [h.inside] at hmem
      obtain (⟨f, hf, hx⟩ | ⟨f, hf, hrim, hx⟩) | ⟨f, hf, -, hx⟩ := hmem <;>
        rw [(Prod.mk.inj hx).1]
      · exact Or.inr ⟨_, tail_mem_specialPoints f, hf.1, rfl⟩
      · exact Or.inl ⟨tail_mem_specialPoints f, hrim⟩
      · exact Or.inr ⟨_, head_mem_specialPoints f, hf.2, rfl⟩
    · have hmem : (D'.tail e, D'.head e) ∈
          {x | ∃ e, ¬InDisc D' U e ∧ x = (D'.tail e, D'.head e)} := ⟨e, he, rfl⟩
      rw [← hout] at hmem
      obtain ⟨f, hf, hx⟩ := hmem
      rw [(Prod.mk.inj hx).1]
      exact Or.inl ⟨tail_mem_specialPoints f, fun hi =>
        Set.eq_empty_iff_forall_notMem.1 ((hfit.2.1 f).resolve_left hf) _
          ⟨left_mem_segment ℝ _ _, hi⟩⟩
  · set c : Fin D.numCrossings := Fin.cast h.numCrossings_eq c'
    have hover : point D' (D'.overEdge c') (overParam D' c') ∈
        segment ℝ (D'.tail (D'.overEdge c')) (D'.head (D'.overEdge c')) :=
      mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (overParam_mem c'), rfl⟩
    have hunder : point D' (D'.overEdge c') (overParam D' c') ∈
        segment ℝ (D'.tail (D'.underEdge c')) (D'.head (D'.underEdge c')) :=
      mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (underParam_mem c'), (point_overParam c').symm⟩
    have hne : D.overEdge c ≠ D.underEdge c := fun he =>
      (D.crosses c).1 (by rw [he]; simp [det2, mul_comm])
    rcases lt_or_ge (c : ℕ) m with hlt | hge
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hcross c c' rfl hlt
      rw [← h₁, ← h₂] at hover
      rw [← h₃, ← h₄] at hunder
      refine Or.inl ⟨mem_specialPoints_of_mem_segments hne hover hunder, fun hi =>
        Set.eq_empty_iff_forall_notMem.1 (hfit.2.2.1 c hlt) _
          ⟨segment_subset_convexHull ?_ ?_ hover, hi⟩⟩ <;> simp [corners]
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.crossing c c' rfl hge
      rw [h₁, h₂, ← image_segment] at hover
      rw [h₃, h₄, ← image_segment] at hunder
      obtain ⟨v, hv, hvz⟩ := hover
      obtain ⟨w, hw, hwz⟩ := hunder
      obtain rfl : v = w := (rescale o hr).injective (by simp [hvz, hwz])
      exact Or.inr ⟨v, mem_specialPoints_of_mem_segments hne hv hw,
        hconv.convex.segment_subset (hfit.2.2.2 c hge).1.1 (hfit.2.2.2 c hge).1.2 hv, hvz⟩

/-- A point of the shrunk diagram is outside the disc, in the copy or on a radius to a corner
outside. -/
theorem cases_of_mem_diagramSupport (h : IsShrunk U m o r D D') (hr : r ∈ Icc (0 : ℝ) 1)
    {x : ℝ × ℝ} (hx : x ∈ diagramSupport D') :
    x ∉ interior U ∨ x ∈ AffineMap.homothety o r '' U ∨
      ∃ p ∈ specialPoints D, p ∉ interior U ∧ x ∈ segment ℝ o p := by
  obtain ⟨hconv, -, -, -, -, -, hfit', -, -⟩ := h.agree
  obtain ⟨e, he⟩ := mem_iUnion.1 hx
  by_cases hin : InDisc D' U e
  · refine Or.inr ?_
    have hstub : ∀ p, AffineMap.homothety o r p ∈ segment ℝ o p := fun p => by
      rw [AffineMap.homothety_eq_lineMap, segment_eq_image_lineMap]
      exact mem_image_of_mem _ hr
    have hmem : (D'.tail e, D'.head e) ∈
        {x | ∃ e, InDisc D' U e ∧ x = (D'.tail e, D'.head e)} := ⟨e, hin, rfl⟩
    rw [h.inside] at hmem
    obtain (⟨f, hf, hx'⟩ | ⟨f, -, hrim, hx'⟩) | ⟨f, -, hrim, hx'⟩ := hmem <;>
      rw [(Prod.mk.inj hx').1, (Prod.mk.inj hx').2] at he
    · rw [← image_segment] at he
      exact Or.inl (image_mono (hconv.convex.segment_subset hf.1 hf.2) he)
    · exact Or.inr ⟨_, tail_mem_specialPoints f, hrim,
        (convex_segment o _).segment_subset (right_mem_segment ℝ _ _) (hstub _) he⟩
    · exact Or.inr ⟨_, head_mem_specialPoints f, hrim,
        (convex_segment o _).segment_subset (hstub _) (right_mem_segment ℝ _ _) he⟩
  · exact Or.inl fun hi =>
      Set.eq_empty_iff_forall_notMem.1 ((hfit'.2.1 e).resolve_left hin) _ ⟨he, hi⟩

end IsShrunk

/-- For a small ratio one band round the centre of the disc frames both shrunk tangles: the copy
of the disc lies inside, the diagrams meet it only at heights between its edges, their special
points in it are inside and the tilt separates their special points. -/
theorem exists_frame_isShrunk (D D₂ : DrawnDiagram) {o : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε A M r : ℝ, 0 < A ∧ 0 < M ∧ r ∈ Ioo 0 1 ∧
      (∀ x, x - o ∈ closedRegion (band ε (-A) A M) → x ∈ interior (roundDisc o ρ)) ∧
      (∀ x ∈ roundDisc o ρ, AffineMap.homothety o r x - o ∈ openRegion (band ε (-A) A M)) ∧
      ∀ E, E = D ∨ E = D₂ → ∀ (E₁ : DrawnDiagram) (m : ℕ), IsShrunk (roundDisc o ρ) m o r E E₁ →
        (∀ x ∈ diagramSupport E₁, x - o ∈ closedRegion (band ε (-A) A M) →
          (x - o).2 ∈ Ioo (-M) M) ∧
        (∀ z ∈ specialPoints E₁, z - o ∈ closedRegion (band ε (-A) A M) →
          z - o ∈ openRegion (band ε (-A) A M)) ∧
        InjOn (tilt ε) (specialPoints E₁) ∧
        ∀ c : Fin E₁.numCrossings, m ≤ c → ∀ z ∈ corners E₁ c,
          z - o ∈ openRegion (band ε (-A) A M) := by
  classical
  set U := roundDisc o ρ with hU
  set T := specialPoints D ∪ specialPoints D₂
  obtain ⟨ε, A, M, r₀, hA, hM, hr₀, hr₀1, hband, hstub, hsmall⟩ :=
    exists_frame hρ (T.filter (· ∉ interior U)) (T.filter (· ∈ U))
      fun z hz => (Finset.mem_filter.1 hz).2
  obtain ⟨hcopy, hinj⟩ := hsmall (r₀ / 2) ⟨half_pos hr₀, half_lt_self hr₀⟩
  refine ⟨ε, A, M, r₀ / 2, hA, hM, ⟨half_pos hr₀, by linarith⟩, hband, hcopy,
    fun E hE E₁ m hS => ?_⟩
  have hT : ∀ v ∈ specialPoints E, v ∈ T := fun v hv => by
    rcases hE with rfl | rfl
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ hv
  have hr : r₀ / 2 ≠ 0 := (half_pos hr₀).ne'
  refine ⟨fun x hx hxB => ?_, fun z hz hzB => ?_, fun a ha b hb hab => hinj ?_ ?_ hab,
    fun c hc z hz => ?_⟩
  · rcases hS.cases_of_mem_diagramSupport ⟨(half_pos hr₀).le, by linarith⟩ hx with
      hout | ⟨y, hy, rfl⟩ | ⟨p, hp, hpi, hxp⟩
    · exact absurd (hband x hxB) hout
    · exact (mem_openRegion_band.1 (hcopy y hy)).2
    · exact hstub p (Finset.mem_filter.2 ⟨hT p hp, hpi⟩) x hxp hxB
  · rcases hS.cases_of_mem_specialPoints hr hz with ⟨-, hout⟩ | ⟨v, -, hvU, rfl⟩
    · exact absurd (hband z hzB) hout
    · exact hcopy v hvU
  · rcases hS.cases_of_mem_specialPoints hr ha with ⟨hv, hout⟩ | ⟨v, hv, hvU, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hT a hv, hout⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hT v hv, hvU⟩))
  · rcases hS.cases_of_mem_specialPoints hr hb with ⟨hv, hout⟩ | ⟨v, hv, hvU, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hT b hv, hout⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hT v hv, hvU⟩))
  · rw [hS.corners_eq (c := Fin.cast hS.numCrossings_eq c) rfl hc] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    obtain ⟨-, -, -, hin⟩ := hS.agree.2.2.2.2.2.1
    obtain ⟨ho, hu⟩ := hin (Fin.cast hS.numCrossings_eq c) hc
    refine hcopy v ?_
    rcases hv with rfl | rfl | rfl | rfl
    exacts [ho.1, ho.2, hu.1, hu.2]

end FloerLinks.InnerMoves
