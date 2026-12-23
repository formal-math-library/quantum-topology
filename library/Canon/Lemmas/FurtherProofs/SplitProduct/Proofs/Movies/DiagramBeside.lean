/-
A change in a disc, with a still diagram beside it.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FurtherProofs.SplitProduct.JointStates

/-!
# Diagrams that agree outside a disc, beside a still one

Two diagrams that agree outside a disc right of the axis still agree there with one diagram put
left of the axis beside each: the crossings outside are those of the still diagram followed by
those of the first, and inside nothing changes.

## Main results

* `FurtherProofs.SplitProduct.Beside.agreeOutside`: they agree outside.
* `FurtherProofs.SplitProduct.Beside.sameInside`: they are the same inside.
* `FurtherProofs.SplitProduct.Beside.sameOuter_joint_iff`: states that agree outside.
-/

open GlFoam FoamCat Set

namespace FurtherProofs.SplitProduct.Beside

variable {D D₁ D₂ E₁ E₂ : DrawnDiagram} (B : Beside D D₁ D₂) (B' : Beside D E₁ E₂)
  {U : Set (ℝ × ℝ)} {m : ℕ}

theorem corners_eq (x : Fin D.numCrossings ⊕ Fin D₁.numCrossings) :
    corners D₂ (B.cross x) = Sum.elim (corners D) (corners D₁) x := by
  simp only [corners, B.over_eq, B.under_eq, B.tail_eq, B.head_eq]
  rcases x with c | c <;> rfl

theorem innerState_joint (r : D.State) (r' : D₁.State) (i : ℕ) :
    innerState D₂ (D.numCrossings + m) (B.joint (r, r')) i = innerState D₁ m r' i := by
  have hn : D₂.numCrossings = D.numCrossings + D₁.numCrossings := by
    have h := Fintype.card_congr B.cross
    simpa using h.symm
  unfold innerState
  by_cases h : m + i < D₁.numCrossings
  · rw [dif_pos h, dif_pos (show D.numCrossings + m + i < D₂.numCrossings by omega)]
    have e : (⟨D.numCrossings + m + i, by omega⟩ : Fin D₂.numCrossings) =
        B.cross (.inr ⟨m + i, h⟩) := Fin.ext (by rw [B.cross_val]; simp [joinedNumber, add_assoc])
    rw [e]
    exact B.joint_val r r' (.inr ⟨m + i, h⟩)
  · rw [dif_neg h, dif_neg (show ¬D.numCrossings + m + i < D₂.numCrossings by omega)]

theorem sameOuter_joint_iff (r u : D.State) (r' : D₁.State) (u' : E₁.State) :
    SameOuter D₂ E₂ (D.numCrossings + m) (B.joint (r, r')) (B'.joint (u, u')) ↔
      r = u ∧ SameOuter D₁ E₁ m r' u' := by
  constructor
  · intro h
    refine ⟨funext fun a => Fin.ext ?_, fun c c' hc hm => ?_⟩
    · have := h (B.cross (.inl a)) (B'.cross (.inl a)) (by rw [B.cross_val, B'.cross_val]; rfl)
        (by rw [B.cross_val]; exact Nat.lt_add_right _ a.isLt)
      simpa [B.joint_val, B'.joint_val] using this
    · have := h (B.cross (.inr c)) (B'.cross (.inr c'))
        (by rw [B.cross_val, B'.cross_val]; simp [joinedNumber, hc])
        (by rw [B.cross_val]; simp [joinedNumber, hm])
      simpa [B.joint_val, B'.joint_val] using this
  · rintro ⟨rfl, h⟩ c c' hc hm
    obtain ⟨a | b, rfl⟩ := B.cross.surjective c <;>
      obtain ⟨a' | b', rfl⟩ := B'.cross.surjective c' <;>
      simp only [B.cross_val, B'.cross_val, joinedNumber, Sum.elim_inl, Sum.elim_inr] at hc hm <;>
      simp only [B.joint_val, B'.joint_val, Sum.elim_inl, Sum.elim_inr]
    · rw [Fin.ext hc]
    · exact absurd hc (by omega)
    · exact absurd hc (by omega)
    · exact h b b' (by omega) (by omega)

variable (hright : U ⊆ {p | 0 < p.1})
include hright

theorem not_inDisc_left (e : Fin D.numEdges) : ¬InDisc D₂ U (B.edge (.inl e)) := fun h => by
  have hpos : 0 < (D₂.tail (B.edge (.inl e))).1 := hright h.1
  rw [B.tail_eq] at hpos
  exact lt_asymm hpos (B.left e).1

omit hright in
theorem inDisc_right (e : Fin D₁.numEdges) :
    InDisc D₂ U (B.edge (.inr e)) ↔ InDisc D₁ U e := by
  simp [InDisc, B.tail_eq, B.head_eq]

include B in
theorem fitsDisc (h : FitsDisc D₁ U m) : FitsDisc D₂ U (D.numCrossings + m) := by
  obtain ⟨hm, hseg, hout, hin⟩ := h
  have hcard : D₂.numCrossings = D.numCrossings + D₁.numCrossings := by
    have h := Fintype.card_congr B.cross
    simpa using h.symm
  have hneg : Convex ℝ {p : ℝ × ℝ | p.1 < 0} :=
    convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0
  refine ⟨by omega, fun e => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨e | e, rfl⟩ := B.edge.surjective e
    · refine .inr (eq_empty_iff_forall_notMem.2 fun q hq => ?_)
      rw [B.tail_eq, B.head_eq] at hq
      have hlt : q.1 < 0 := hneg.segment_subset (B.left e).1 (B.left e).2 hq.1
      exact lt_asymm (hright (interior_subset hq.2) : 0 < q.1) hlt
    · refine (hseg e).imp (B.inDisc_right e).2 fun h => ?_
      rwa [B.tail_eq, B.head_eq]
  · obtain ⟨a | b, rfl⟩ := B.cross.surjective c <;>
      simp only [B.cross_val, joinedNumber, Sum.elim_inl, Sum.elim_inr] at hc <;>
      rw [B.corners_eq]
    · refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
      have hlt : q.1 < 0 := convexHull_min (by
        simp only [Sum.elim_inl, corners, insert_subset_iff, singleton_subset_iff]
        exact ⟨(B.left _).1, (B.left _).2, (B.left _).1, (B.left _).2⟩) hneg hq.1
      exact lt_asymm (hright (interior_subset hq.2) : 0 < q.1) hlt
    · exact hout b (by omega)
  · obtain ⟨a | b, rfl⟩ := B.cross.surjective c <;>
      simp only [B.cross_val, joinedNumber, Sum.elim_inl, Sum.elim_inr] at hc <;>
      rw [B.over_eq, B.under_eq]
    · omega
    · exact ⟨(B.inDisc_right _).2 (hin b (by omega)).1, (B.inDisc_right _).2 (hin b (by omega)).2⟩

include B in
theorem sameInside : SameInside D₁ D₂ U m (D.numCrossings + m) := by
  have hcard : D₂.numCrossings = D.numCrossings + D₁.numCrossings := by
    have h := Fintype.card_congr B.cross
    simpa using h.symm
  refine ⟨?_, by omega, fun c c' hc he => ?_⟩
  · ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨B.edge (.inr e), (B.inDisc_right e).2 he, by rw [B.tail_eq, B.head_eq]; rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e | e, rfl⟩ := B.edge.surjective e
      · exact absurd he (B.not_inDisc_left hright e)
      · exact ⟨e, (B.inDisc_right e).1 he, by rw [B.tail_eq, B.head_eq]; rfl⟩
  · obtain rfl : c' = B.cross (.inr c) := Fin.ext (by
      rw [B.cross_val]
      simp only [joinedNumber, Sum.elim_inr]
      omega)
    simp [B.over_eq, B.under_eq, B.tail_eq, B.head_eq]

include B B' in
theorem agreeOutside (h : AgreeOutside D₁ E₁ U m) :
    AgreeOutside D₂ E₂ U (D.numCrossings + m) := by
  obtain ⟨hU, hUc, hne, -, -, hfit, hfit', hset, hcross⟩ := h
  have key : ∀ {F₁ F₂ : DrawnDiagram} (C : Beside D F₁ F₂),
      {x | ∃ e, ¬InDisc F₂ U e ∧ x = (F₂.tail e, F₂.head e)} =
        {x | ∃ e, x = (D.tail e, D.head e)} ∪
          {x | ∃ e, ¬InDisc F₁ U e ∧ x = (F₁.tail e, F₁.head e)} := fun C => by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e | e, rfl⟩ := C.edge.surjective e <;> rw [C.tail_eq, C.head_eq]
      exacts [.inl ⟨e, rfl⟩, .inr ⟨e, mt (C.inDisc_right e).2 he, rfl⟩]
    · rintro (⟨e, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨C.edge (.inl e), C.not_inDisc_left hright e, by rw [C.tail_eq, C.head_eq]; rfl⟩
      · exact ⟨C.edge (.inr e), mt (C.inDisc_right e).1 he,
          by rw [C.tail_eq, C.head_eq]; rfl⟩
  refine ⟨hU, hUc, hne, B.uncoloured, B'.uncoloured, B.fitsDisc hright hfit,
    B'.fitsDisc hright hfit', by rw [key B, key B', hset], fun c c' hc hm => ?_⟩
  obtain ⟨a | b, rfl⟩ := B.cross.surjective c <;>
    obtain ⟨a' | b', rfl⟩ := B'.cross.surjective c' <;>
    simp only [B.cross_val, B'.cross_val, joinedNumber, Sum.elim_inl, Sum.elim_inr] at hc hm <;>
    simp only [B.over_eq, B'.over_eq, B.under_eq, B'.under_eq, B.tail_eq, B'.tail_eq, B.head_eq,
      B'.head_eq, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  · rw [Fin.ext hc]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd hc (by omega)
  · exact absurd hc (by omega)
  · exact hcross b b' (by omega) (by omega)

end FurtherProofs.SplitProduct.Beside
