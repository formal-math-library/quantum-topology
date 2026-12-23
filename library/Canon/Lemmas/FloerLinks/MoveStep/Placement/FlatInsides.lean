/-
The arcs and circles of a drawn diagram in a disc without crossings.
-/
import Canon.Lemmas.FloerLinks.Locality.Joined
import Canon.Lemmas.FloerLinks.MoveStep.Placement.BigonMove

/-!
# Insides without crossings

In a strictly convex disc without crossings the segments of different arcs do not meet, so a
connected part of the inside lies on one arc, and every piece that reaches the rim is an arc.

## Main results

* `FloerLinks.MovePlacement.mem_frontier_of_isEntry`: arcs begin on the rim.
* `FloerLinks.MovePlacement.exists_entry_of_frontier`: a piece that reaches the rim has an
  entry.
* `FloerLinks.MovePlacement.sameArc_of_isPreconnected`: a connected part lies on one arc.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- A segment in the disc has its inner points inside. -/
theorem openSegment_subset_of_inDisc (hU : StrictConvex ℝ U) {e : Fin D.numEdges}
    (he : InDisc D U e) : openSegment ℝ (D.tail e) (D.head e) ⊆ interior U :=
  hU.openSegment_subset he.1 he.2 (D.tail_ne_head e)

/-- The points of a segment in the disc that are not inside are its ends. -/
theorem eq_end_of_notMem_interior (hU : StrictConvex ℝ U) {e : Fin D.numEdges}
    (he : InDisc D U e) {x : ℝ × ℝ} (hx : x ∈ segment ℝ (D.tail e) (D.head e))
    (hni : x ∉ interior U) : x = D.tail e ∨ x = D.head e := by
  by_contra hne
  push Not at hne
  exact hni (openSegment_subset_of_inDisc hU he
    (mem_openSegment_of_ne_left_right (Ne.symm hne.1) (Ne.symm hne.2) hx))

/-- A segment with an inner point of the disc is in the disc. -/
theorem inDisc_of_mem_interior (hfit : FitsDisc D U m) {e : Fin D.numEdges} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (hi : x ∈ interior U) : InDisc D U e :=
  (hfit.2.1 e).resolve_right fun h => eq_empty_iff_forall_notMem.1 h x ⟨hx, hi⟩

/-- A segment before one in the disc at an inner point is in the disc. -/
theorem not_isEntry_of_mem_interior (hfit : FitsDisc D U m) {e : Fin D.numEdges}
    (hi : D.tail e ∈ interior U) : ¬ IsEntry D U e := fun h =>
  let ⟨e', he'⟩ := (D.existsUnique_prev e).exists
  h.2 e' he' (inDisc_of_mem_interior hfit (right_mem_segment ℝ _ _) (he' ▸ hi))

/-- **Arcs begin on the rim.** -/
theorem mem_frontier_of_isEntry (hfit : FitsDisc D U m) {e : Fin D.numEdges}
    (he : IsEntry D U e) : D.tail e ∈ frontier U :=
  ⟨subset_closure he.1.1, fun hi => not_isEntry_of_mem_interior hfit hi he⟩

/-- Arcs end on the rim. -/
theorem mem_frontier_of_isExit (hfit : FitsDisc D U m) {e : Fin D.numEdges}
    (he : IsExit D U e) : D.head e ∈ frontier U :=
  ⟨subset_closure he.1.2, fun hi =>
    let ⟨e', he'⟩ := (D.existsUnique_next e).exists
    he.2 e' he' (inDisc_of_mem_interior hfit (left_mem_segment ℝ _ _) (he' ▸ hi))⟩

/-- A segment in the disc with its start on the rim is an entry. -/
theorem isEntry_of_notMem_interior (ht : TouchesRimAtEnds D U) {e : Fin D.numEdges}
    (he : InDisc D U e) (hni : D.tail e ∉ interior U) : IsEntry D U e := by
  obtain ⟨e₀, hn, hh⟩ := (ht e he).1.resolve_left hni
  exact ⟨he, fun e' he' => D.head_injective (hh.trans he'.symm) ▸ hn⟩

/-- A segment in the disc with its end on the rim is an exit. -/
theorem isExit_of_notMem_interior (ht : TouchesRimAtEnds D U) {e : Fin D.numEdges}
    (he : InDisc D U e) (hni : D.head e ∉ interior U) : IsExit D U e := by
  obtain ⟨e₀, hn, hh⟩ := (ht e he).2.resolve_left hni
  exact ⟨he, fun e' he' => D.tail_injective (hh.trans he'.symm) ▸ hn⟩

/-- The piece of an exit has an entry. -/
theorem exists_entry_of_isExit {f : Fin D.numEdges} (hf : IsExit D U f) :
    ∃ x, IsEntry D U x ∧ SameArc D U x f := by
  by_contra hno
  push Not at hno
  let S := {y : Fin D.numEdges // SameArc D U f y}
  have hin : ∀ y : S, InDisc D U y.1 := fun y => by
    rcases y.2.cases_tail with h | ⟨b, -, hb⟩
    exacts [h.symm ▸ hf.1, hb.2.1]
  have hprev : ∀ y : S, ∃ z : S, D.head z.1 = D.tail y.1 := fun y => by
    obtain ⟨e', he'⟩ := (D.existsUnique_prev y.1).exists
    have hne : ¬ IsEntry D U y.1 := fun h => hno _ h (sameArc_symm y.2)
    simp only [IsEntry, not_and, not_forall, not_not] at hne
    obtain ⟨e'', he'', hin''⟩ := hne (hin y)
    obtain rfl := D.head_injective (he''.trans he'.symm)
    exact ⟨⟨e'', y.2.tail ⟨hin y, hin'', .inr he''.symm⟩⟩, he''⟩
  choose P hP using hprev
  have hinj : Function.Injective P := fun y y' h =>
    Subtype.ext (D.tail_injective ((hP y).symm.trans ((congrArg _ (congrArg Subtype.val h)).trans
      (hP y'))))
  obtain ⟨g, hg⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨f, Relation.ReflTransGen.refl⟩
  refine hf.2 g.1 ?_ (hin g)
  have h := hP g
  rw [hg] at h
  exact h.symm

/-- **A piece that reaches the rim has an entry.** -/
theorem exists_entry_of_frontier (hU : StrictConvex ℝ U) (ht : TouchesRimAtEnds D U)
    {e : Fin D.numEdges} (he : InDisc D U e) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (hni : x ∉ interior U) :
    ∃ y, IsEntry D U y ∧ SameArc D U y e := by
  rcases eq_end_of_notMem_interior hU he hx hni with rfl | rfl
  · exact ⟨e, isEntry_of_notMem_interior ht he hni, .refl⟩
  · exact exists_entry_of_isExit (isExit_of_notMem_interior ht he hni)

/-- Without crossings in the disc segments there meet only if they follow one another. -/
theorem sameArc_of_mem_segment (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m)
    (hn : D.numCrossings = m) {e e' : Fin D.numEdges} (he : InDisc D U e)
    (he' : InDisc D U e') {x : ℝ × ℝ} (hx : x ∈ segment ℝ (D.tail e) (D.head e))
    (hx' : x ∈ segment ℝ (D.tail e') (D.head e')) : SameArc D U e e' := by
  by_cases hee : e = e'
  · exact hee ▸ .refl
  have hcross : ∀ c, ¬InDisc D U (D.overEdge c) := fun c hc => by
    obtain ⟨q, hq, -⟩ := (D.crosses c).2
    refine eq_empty_iff_forall_notMem.1 (hfit.2.2.1 c (hn ▸ c.2)) q
      ⟨?_, openSegment_subset_of_inDisc hU hc hq⟩
    refine (convex_convexHull ℝ _).segment_subset ?_ ?_ (openSegment_subset_segment ℝ _ _ hq) <;>
      exact subset_convexHull ℝ _ (by simp [corners])
  obtain ⟨h₁, h₂⟩ := D.meet e e' hee
    (fun c => ⟨fun h => hcross c (h.1 ▸ he), fun h => hcross c (h.1 ▸ he')⟩) ⟨hx, hx'⟩
  rcases h₁ with rfl | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    try simp only [mem_singleton_iff] at *
  · exact absurd (D.tail_injective h₂) hee
  · exact .single ⟨he, he', .inr h₂⟩
  · exact .single ⟨he, he', .inl (h₂.symm.trans h₁)⟩
  · exact absurd (D.head_injective (h₁.symm.trans h₂)) hee

/-- **A connected part of an inside without crossings lies on one arc.** -/
theorem sameArc_of_isPreconnected (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m)
    (hn : D.numCrossings = m) {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hsub : S ⊆ Locality.insideSupport U D) {e e' : Fin D.numEdges} (he : InDisc D U e)
    (he' : InDisc D U e') {x x' : ℝ × ℝ} (hx : x ∈ segment ℝ (D.tail e) (D.head e))
    (hxS : x ∈ S) (hx' : x' ∈ segment ℝ (D.tail e') (D.head e')) (hxS' : x' ∈ S) :
    SameArc D U e e' := by
  classical
  by_contra hno
  let K : Prop → Set (ℝ × ℝ) := fun p => ⋃ f ∈ {f | InDisc D U f ∧ (SameArc D U e f ↔ p)},
    segment ℝ (D.tail f) (D.head f)
  have hcl : ∀ p, IsClosed (K p) := fun p => (toFinite _).isClosed_biUnion fun f _ => by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hcover : S ⊆ K True ∪ K False := fun y hy => by
    obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 (hsub hy)
    rcases em (SameArc D U e f) with h | h
    · exact .inl (mem_biUnion ⟨hf, iff_true_intro h⟩ hyf)
    · exact .inr (mem_biUnion ⟨hf, iff_false_intro h⟩ hyf)
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hS _ _ (hcl True) (hcl False) hcover
    ⟨x, hxS, mem_biUnion ⟨he, iff_true_intro .refl⟩ hx⟩
    ⟨x', hxS', mem_biUnion ⟨he', iff_false_intro hno⟩ hx'⟩
  obtain ⟨f, ⟨hf, hef⟩, hyf⟩ := mem_iUnion₂.1 hy
  obtain ⟨f', ⟨hf', hef'⟩, hyf'⟩ := mem_iUnion₂.1 hy'
  exact hef'.1 ((of_iff_true hef).trans (sameArc_of_mem_segment hU hfit hn hf hf' hyf hyf'))

end FloerLinks.MovePlacement

end
