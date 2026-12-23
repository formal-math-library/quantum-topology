import Canon.KhovanovRozansky.LinkResolution
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.CircleCard

/-!
# The circles of the resolutions of a link diagram

Deleting the wide edges of a resolution of an oriented link diagram leaves the circles of a
state of the diagram: the state that smooths a crossing along the orientation where the
resolution is the oriented one, and against it where the resolution has a wide edge.  On a
planar diagram, changing a state at one crossing changes the number of circles by one, so the
number of wide edges plus the number of circles left when the wide edges are deleted has the
parity `p(Γ)` of the resolution.

## Main statements

* `KhovanovRozansky.natCard_quot_joined_resolution`: the circles left when the wide edges of a
  resolution are deleted are the circles of the state `KhovanovRozansky.resolutionState`.
* `KhovanovRozansky.parity_resolution_eq_numCircles`: on a planar diagram, the parity
  of a resolution.
-/

namespace KhovanovRozansky

open Diagram

variable (D : Diagram.PD) (o : D.Orientation)

/-- The state of a diagram whose circles are those left when the wide edges of the resolution
chosen by `s` are deleted: at a crossing with the oriented resolution it smooths along the
orientation, at a crossing with a wide edge it joins the two strands that leave the crossing. -/
def resolutionState (s : Fin D.numCrossings → Bool) : D.State :=
  fun c => D.isOver (c, linkOutIndex D o c) == s c

/-- The smoothing of the state of a resolution at a crossing with a wide edge joins the two ends
at which the strands leave, and the two ends at which they arrive. -/
theorem smooth_resolutionState_of_true {s : Fin D.numCrossings → Bool} {c : D.Crossing}
    (hs : s c = true) :
    D.smooth (resolutionState D o s) (c, linkOutIndex D o c) = (c, linkOutIndex D o c + 1) ∧
    D.smooth (resolutionState D o s) (c, linkOutIndex D o c + 1) = (c, linkOutIndex D o c) ∧
    D.smooth (resolutionState D o s) (c, linkOutIndex D o c + 2) = (c, linkOutIndex D o c + 3) ∧
    D.smooth (resolutionState D o s) (c, linkOutIndex D o c + 3)
      = (c, linkOutIndex D o c + 2) := by
  have h1 := D.isOver_rot c (linkOutIndex D o c)
  have h2 := D.isOver_rot c (linkOutIndex D o c + 1)
  have h3 := D.isOver_rot c (linkOutIndex D o c + 2)
  have e2 : linkOutIndex D o c + 1 + 1 = linkOutIndex D o c + 2 := by ring
  have e3 : linkOutIndex D o c + 2 + 1 = linkOutIndex D o c + 3 := by ring
  rw [e2] at h2
  rw [e3] at h3
  unfold PD.smooth resolutionState
  simp only [hs, h1, h2, h3]
  cases D.isOver (c, linkOutIndex D o c) <;> simp <;> ring_nf <;> simp

/-- The smoothing of the state of a resolution at a crossing with the oriented resolution joins
each end at which a strand arrives to the end at which a strand leaves on the same side. -/
theorem smooth_resolutionState_of_false {s : Fin D.numCrossings → Bool} {c : D.Crossing}
    (hs : s c = false) :
    D.smooth (resolutionState D o s) (c, linkOutIndex D o c) = (c, linkOutIndex D o c + 3) ∧
    D.smooth (resolutionState D o s) (c, linkOutIndex D o c + 3) = (c, linkOutIndex D o c) ∧
    D.smooth (resolutionState D o s) (c, linkOutIndex D o c + 1) = (c, linkOutIndex D o c + 2) ∧
    D.smooth (resolutionState D o s) (c, linkOutIndex D o c + 2)
      = (c, linkOutIndex D o c + 1) := by
  have h1 := D.isOver_rot c (linkOutIndex D o c)
  have h2 := D.isOver_rot c (linkOutIndex D o c + 1)
  have h3 := D.isOver_rot c (linkOutIndex D o c + 2)
  have e2 : linkOutIndex D o c + 1 + 1 = linkOutIndex D o c + 2 := by ring
  have e3 : linkOutIndex D o c + 2 + 1 = linkOutIndex D o c + 3 := by ring
  rw [e2] at h2
  rw [e3] at h3
  unfold PD.smooth resolutionState
  simp only [hs, h1, h2, h3]
  cases D.isOver (c, linkOutIndex D o c) <;> simp <;> ring_nf <;> simp <;> decide

/-- Two ends of the strands at a crossing that the smoothing of the state of a resolution joins
carry marks that are joined, in one direction or the other, when the wide edges of the
resolution are deleted. -/
theorem eqvGen_joined_edgeOf_smooth (s : Fin D.numCrossings → Bool) (d : D.Dart) :
    Relation.EqvGen (resolution D o s).Joined (D.edgeOf d)
      (D.edgeOf (D.smooth (resolutionState D o s) d)) := by
  obtain ⟨c, i⟩ := d
  have hi : i = linkOutIndex D o c ∨ i = linkOutIndex D o c + 1 ∨ i = linkOutIndex D o c + 2 ∨
      i = linkOutIndex D o c + 3 := by
    generalize linkOutIndex D o c = j
    revert i j
    decide
  have hc : c ∈ List.finRange D.numCrossings := List.mem_finRange c
  cases hs : s c
  · obtain ⟨h0, h3, h1, h2⟩ := smooth_resolutionState_of_false D o hs
    have ha : (resolutionMarks D o c 0, resolutionMarks D o c 3) ∈ (resolution D o s).arcs :=
      List.mem_append_left _ (List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [hs]⟩,
        List.mem_cons_self⟩)
    have hb : (resolutionMarks D o c 1, resolutionMarks D o c 2) ∈ (resolution D o s).arcs :=
      List.mem_append_left _ (List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [hs]⟩,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rcases hi with rfl | rfl | rfl | rfl
    · rw [h0]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl hb))
    · rw [h1]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl ha))
    · rw [h2]
      exact Relation.EqvGen.rel _ _ (Or.inl ha)
    · rw [h3]
      exact Relation.EqvGen.rel _ _ (Or.inl hb)
  · obtain ⟨h0, h1, h2, h3⟩ := smooth_resolutionState_of_true D o hs
    have hw : resolutionMarks D o c ∈ (resolution D o s).wide :=
      List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, hs⟩, rfl⟩
    rcases hi with rfl | rfl | rfl | rfl
    · rw [h0]
      exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inr ⟨_, hw, Or.inl ⟨rfl, rfl⟩⟩))
    · rw [h1]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨_, hw, Or.inl ⟨rfl, rfl⟩⟩)
    · rw [h2]
      exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inr ⟨_, hw, Or.inr ⟨rfl, rfl⟩⟩))
    · rw [h3]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨_, hw, Or.inr ⟨rfl, rfl⟩⟩)

/-- Marks that are joined when the wide edges of a resolution are deleted lie on one circle of
the state of the resolution. -/
theorem circleOf_eq_of_joined (s : Fin D.numCrossings → Bool) {m m' : D.Edge}
    (h : (resolution D o s).Joined m m') :
    D.circleOf (resolutionState D o s) m = D.circleOf (resolutionState D o s) m' := by
  rcases h with h | ⟨t, ht, h⟩
  · rcases List.mem_append.1 (show (m', m) ∈ resolutionArcs D o s from h) with h | h
    · obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 h
      have hs : s c = false := by simpa using (List.mem_filter.1 hc).2
      obtain ⟨h0, h3, h1, h2⟩ := smooth_resolutionState_of_false D o hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := D.dartCircle_smooth (resolutionState D o s) (c, linkOutIndex D o c + 2)
        rw [h2] at this
        exact this.symm
      · have := D.dartCircle_smooth (resolutionState D o s) (c, linkOutIndex D o c + 3)
        rw [h3] at this
        exact this.symm
    · obtain ⟨l, -, hl⟩ := List.mem_map.1 h
      rw [Prod.mk.injEq] at hl
      rw [← hl.1, ← hl.2]
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (show t ∈ resolutionWide D o s from ht)
    have hs : s c = true := (List.mem_filter.1 hc).2
    obtain ⟨h0, h1, h2, h3⟩ := smooth_resolutionState_of_true D o hs
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := D.dartCircle_smooth (resolutionState D o s) (c, linkOutIndex D o c + 1)
      rw [h1] at this
      exact this.symm
    · have := D.dartCircle_smooth (resolutionState D o s) (c, linkOutIndex D o c + 3)
      rw [h3] at this
      exact this.symm

/-- Two darts on one circle of the state of a resolution carry marks that are joined when the
wide edges of the resolution are deleted. -/
theorem eqvGen_joined_of_circleSetoid (s : Fin D.numCrossings → Bool) {d d' : D.Dart}
    (h : StateCircles.circleSetoid D.edge (D.smooth (resolutionState D o s)) d d') :
    Relation.EqvGen (resolution D o s).Joined (D.edgeOf d) (D.edgeOf d') := by
  induction h with
  | rel d d' hdd' =>
    rcases hdd' with rfl | rfl
    · have e : D.edgeOf (D.edge d) = D.edgeOf d :=
        congrArg Sum.inl (Quotient.sound ((D.edgeSetoid_iff _ _).2 (Or.inr (D.edge_edge d).symm)))
      rw [e]
      exact Relation.EqvGen.refl _
    · exact eqvGen_joined_edgeOf_smooth D o s d
  | refl d => exact Relation.EqvGen.refl _
  | symm d d' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans d d' d'' _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The circles left when the wide edges of a resolution are deleted are the circles of the
state of the resolution. -/
theorem natCard_quot_joined_resolution (s : Fin D.numCrossings → Bool) :
    Nat.card (Quot (resolution D o s).Joined) = D.numCircles (resolutionState D o s) := by
  rw [← D.card_circle, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quot.lift (D.circleOf (resolutionState D o s)) fun _ _ h => circleOf_eq_of_joined D o s h)
    ⟨?_, ?_⟩)
  · rintro ⟨m⟩ ⟨m'⟩ h
    change D.circleOf (resolutionState D o s) m = D.circleOf (resolutionState D o s) m' at h
    refine Quot.eqvGen_sound ?_
    rcases m with q | l <;> rcases m' with q' | l'
    · induction q using Quotient.inductionOn with
      | _ d =>
        induction q' using Quotient.inductionOn with
        | _ d' =>
          exact eqvGen_joined_of_circleSetoid D o s
            ((D.dartCircle_eq_iff_circleSetoid _ d d').1 h)
    · induction q using Quotient.inductionOn with
      | _ d => exact absurd h (D.dartCircle_ne_loopCircle _ d l')
    · induction q' using Quotient.inductionOn with
      | _ d' => exact absurd h.symm (D.dartCircle_ne_loopCircle _ d' l)
    · rw [D.loopCircle_injective _ h]
      exact Relation.EqvGen.refl _
  · intro C
    obtain ⟨m, rfl⟩ := D.circleOf_surjective (resolutionState D o s) C
    exact ⟨Quot.mk _ m, rfl⟩

/-- In every resolution of a diagram the relation `Follows` is the same: a mark follows another
when the two lie on the same side of a crossing, one on the strand arriving and one on the
strand leaving, or when both are the mark of a component without crossings. -/
theorem follows_resolution_iff (s : Fin D.numCrossings → Bool) (m m' : D.Edge) :
    (resolution D o s).Follows m m' ↔
      (∃ c, (resolutionMarks D o c 3 = m ∧ resolutionMarks D o c 0 = m') ∨
        (resolutionMarks D o c 2 = m ∧ resolutionMarks D o c 1 = m')) ∨
      ∃ l, loopArc D l = m ∧ loopArc D l = m' := by
  show ((m', m) ∈ resolutionArcs D o s ∨ ∃ t ∈ resolutionWide D o s, _) ↔ _
  simp only [resolutionArcs, resolutionWide, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ((⟨c, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨l, h1, h2⟩) | ⟨t, ⟨c, -, rfl⟩, h⟩)
    · exact Or.inl ⟨c, Or.inl ⟨h2.symm, h1.symm⟩⟩
    · exact Or.inl ⟨c, Or.inr ⟨h2.symm, h1.symm⟩⟩
    · exact Or.inr ⟨l, h2, h1⟩
    · exact Or.inl ⟨c, h⟩
  · rintro (⟨c, h⟩ | ⟨l, h1, h2⟩)
    · cases hs : s c
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl ⟨c, hs, Or.inl ⟨h2.symm, h1.symm⟩⟩)
        · exact Or.inl (Or.inl ⟨c, hs, Or.inr ⟨h2.symm, h1.symm⟩⟩)
      · exact Or.inr ⟨_, ⟨c, hs, rfl⟩, h⟩
    · exact Or.inl (Or.inr ⟨l, h2, h1⟩)

/-- The parity `p(Γ)` of every resolution of a diagram is the number of circles of the state
that smooths all crossings along the orientation. -/
theorem parity_resolution_eq_numCircles (s : Fin D.numCrossings → Bool) :
    (resolution D o s).parity = D.numCircles (resolutionState D o fun _ => false) := by
  rw [← natCard_quot_joined_resolution]
  have h : (resolution D o s).Follows = (resolution D o fun _ => false).Joined := by
    funext m m'
    refine propext ((follows_resolution_iff D o s m m').trans
      ((follows_resolution_iff D o (fun _ => false) m m').symm.trans ?_))
    show ((m', m) ∈ resolutionArcs D o (fun _ => false) ∨
        ∃ t ∈ resolutionWide D o (fun _ => false), _) ↔
      ((m', m) ∈ resolutionArcs D o (fun _ => false) ∨
        ∃ t ∈ resolutionWide D o (fun _ => false), _)
    simp [resolutionWide]
  rw [ClosedGraph.parity, h]
  rfl

/-- The number of wide edges of a resolution, as the number of crossings at which `s` is
true. -/
theorem wide_length_resolution (s : Fin D.numCrossings → Bool) :
    (resolution D o s).wide.length = (Finset.univ.filter fun c => s c = true).card := by
  show (resolutionWide D o s).length = _
  rw [resolutionWide, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange _).filter _), List.toFinset_filter, List.toFinset_finRange]

/-- On a planar diagram the number of wide edges of a resolution plus the number of circles left
when the wide edges are deleted has the parity `p(Γ)` of the resolution. -/
theorem wide_length_add_numCircles_resolution (h : D.IsPlanar) (s : Fin D.numCrossings → Bool) :
    (((resolution D o s).wide.length + (resolution D o s).numCirclesDeletingWideEdges : ℕ) :
      ZMod 2) = ((resolution D o s).parity : ZMod 2) := by
  have hk : (resolution D o s).numCirclesDeletingWideEdges
      = D.numCircles (resolutionState D o s) := by
    rw [← natCard_quot_joined_resolution]
    rfl
  have hpl := h.numCircles_add_card_mod_two (resolutionState D o s)
    (resolutionState D o fun _ => false)
  have hcount : (Finset.univ.filter fun c => resolutionState D o s c = true).card
      + (Finset.univ.filter fun c => resolutionState D o (fun _ => false) c = true).card
      = (Finset.univ.filter fun c => s c = true).card
        + 2 * (Finset.univ.filter fun c =>
            D.isOver (c, linkOutIndex D o c) = false ∧ s c = false).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold resolutionState
    cases D.isOver (c, linkOutIndex D o c) <;> cases s c <;> simp
  rw [hk, parity_resolution_eq_numCircles, wide_length_resolution]
  refine (ZMod.natCast_eq_natCast_iff' _ _ 2).2 ?_
  omega

end KhovanovRozansky
