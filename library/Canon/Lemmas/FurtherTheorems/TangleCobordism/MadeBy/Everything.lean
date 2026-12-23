/-
Matchings of all marks, made by an isotopy of the plane.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosureCode
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Matching

/-!
# Matchings made by an isotopy of the plane

An isotopy of the plane takes the ends of the strands at the crossings of one link diagram to those
of another one.  A matching of all marks that goes with it matches all tensor factors, and it is
made by the isotopy.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsRelabelling`: two link diagrams are equal up to the names of the
  ends at their crossings.
* `FurtherTheorems.TangleCobordism.IsCarried`: a matching of all marks goes with such a correspondence.

## Main results

* `FurtherTheorems.TangleCobordism.IsCarried.isMadeBy`: it is made by an isotopy of the plane.
-/

open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The link leaves a crossing at its first outgoing end and at the next one. -/
theorem out_link (c : X.1.Crossing) : X.2.out (c, outIndex (linkOrientation X.1 X.2) c) = true ∧
    X.2.out (c, outIndex (linkOrientation X.1 X.2) c + 1) = true := by
  have h := out_outIndex (linkOrientation X.1 X.2) c
  have h0 := h 0
  rw [add_zero] at h0
  exact ⟨h0, h 1⟩

/-- The sign of a crossing tells whether the strand at its first outgoing end is in front. -/
theorem isPositive_link (c : X.1.Crossing) :
    complex.isPositive (TangleB.PD.ofLinkCode X.1) (linkOrientation X.1 X.2) c =
      !X.1.isOver (c, outIndex (linkOrientation X.1 X.2) c) :=
  congrArg (!·) (X.1.isOver_eq _ _).symm

/-- The ends at the crossings of two oriented link diagrams correspond under `κ`, with their order,
their directions and what is in front. -/
structure IsRelabelling (κ : X.1.Dart ≃ Y.1.Dart) : Prop where
  /-- The next ends correspond. -/
  rot : ∀ d, κ (X.1.rot d) = Y.1.rot (κ d)
  /-- The strands leave the crossings at the same ends. -/
  out : ∀ d, Y.2.out (κ d) = X.2.out d
  /-- The same strands are in front. -/
  isOver : ∀ d, Y.1.isOver (κ d) = X.1.isOver d

namespace IsRelabelling

variable {κ : X.1.Dart ≃ Y.1.Dart} (h : IsRelabelling κ)
include h

/-- The ends at one crossing correspond to those at one crossing, counted from the same one. -/
theorem apply_add (c : X.1.Crossing) (i k : ZMod 4) :
    κ (c, i + k) = ((κ (c, i)).1, (κ (c, i)).2 + k) := by
  have key : ∀ n : ℕ, κ (c, i + n) = ((κ (c, i)).1, (κ (c, i)).2 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h.rot (c, i + n)
      rw [ih] at h1
      push_cast
      rw [← add_assoc, ← add_assoc]
      exact h1
  have h1 := key k.val
  rwa [ZMod.natCast_zmod_val] at h1

/-- The opposite ends correspond. -/
theorem opp (d : X.1.Dart) : κ (X.1.opp d) = Y.1.opp (κ d) :=
  h.apply_add d.1 d.2 2

/-- The first outgoing ends correspond. -/
theorem apply_outIndex (c : X.1.Crossing) :
    κ (c, outIndex (linkOrientation X.1 X.2) c) = ((κ (c, outIndex (linkOrientation X.1 X.2) c)).1,
      outIndex (linkOrientation Y.1 Y.2) (κ (c, outIndex (linkOrientation X.1 X.2) c)).1) := by
  obtain ⟨h1, h2⟩ := out_link c
  refine Prod.ext rfl (outIndex_eq (linkOrientation Y.1 Y.2) _ ?_ ?_).symm
  · exact (h.out _).trans h1
  · have h3 := (h.out _).trans h2
    rwa [h.apply_add] at h3

end IsRelabelling

variable {m : LinkMarking X} {m' : LinkMarking Y}

/-- The matching of all marks goes with the correspondence `κ` of the ends at the crossings: marks
next to corresponding ends are matched, and arcs run between matched marks. -/
structure IsCarried (κ : X.1.Dart ≃ Y.1.Dart) (τ : m.MarkVar ≃. m'.MarkVar) : Prop where
  /-- Every mark of the first diagram is matched. -/
  exists_mem : ∀ x, ∃ x', x' ∈ τ x
  /-- Every mark of the second diagram is matched. -/
  exists_mem' : ∀ x', ∃ x, x' ∈ τ x
  /-- The marks next to corresponding ends at crossings are matched. -/
  markAt : ∀ d, m'.markAt (κ d) ∈ τ (m.markAt d)
  /-- Arcs run between matched marks. -/
  mem_arcs_iff : ∀ x x' y y', x' ∈ τ x → y' ∈ τ y →
    ((x, y) ∈ m.linkArcs ↔ (x', y') ∈ m'.linkArcs)

/-- Arcs with matched ends are matched. -/
theorem arc_mem {τ : m.MarkVar ≃. m'.MarkVar} {j : Fin m.linkArcs.length}
    {j' : Fin m'.linkArcs.length}
    (h : (m'.linkArcs.get j').1 ∈ τ (m.linkArcs.get j).1)
    (h' : (m'.linkArcs.get j').2 ∈ τ (m.linkArcs.get j).2) :
    (.inr (.inl j') : m'.Position) ∈ matchEnds τ (.inr (.inl j)) :=
  mem_matchEnds.2 ⟨.cons h (.cons h' .nil), by simp [LinkMarking.ends]⟩

namespace IsCarried

variable {κ : X.1.Dart ≃ Y.1.Dart} {τ : m.MarkVar ≃. m'.MarkVar} (hτ : IsCarried κ τ)
  (h : IsRelabelling κ)
include hτ h

/-- Corresponding crossings are matched. -/
theorem crossing_mem (c : X.1.Crossing) :
    Sum.inl (κ (c, outIndex (linkOrientation X.1 X.2) c)).1 ∈ matchEnds τ (.inl c) := by
  refine mem_matchEnds.2 ⟨?_, by simp [LinkMarking.ends]⟩
  have key : ∀ k, m'.markAt ((κ (c, outIndex (linkOrientation X.1 X.2) c)).1,
      outIndex (linkOrientation Y.1 Y.2) (κ (c, outIndex (linkOrientation X.1 X.2) c)).1 + k) ∈
        τ (m.markAt (c, outIndex (linkOrientation X.1 X.2) c + k)) := by
    intro k
    have h1 := hτ.markAt (c, outIndex (linkOrientation X.1 X.2) c + k)
    rwa [h.apply_add, h.apply_outIndex] at h1
  have h0 := key 0
  rw [add_zero, add_zero] at h0
  exact .cons (key 1) (.cons h0 (.cons (key 3) (.cons (key 2) .nil)))

/-- Every tensor factor of the first diagram is matched. -/
theorem exists_mem_matchEnds (hl : ∀ l, 0 < m.loopMarks l) (r : m.Position) :
    ∃ r', r' ∈ matchEnds τ r := by
  rcases r with c | j | k
  · exact ⟨_, hτ.crossing_mem h c⟩
  · obtain ⟨x, hx⟩ := hτ.exists_mem (m.linkArcs.get j).1
    obtain ⟨y, hy⟩ := hτ.exists_mem (m.linkArcs.get j).2
    obtain ⟨j', hj'⟩ := List.mem_iff_get.1 ((hτ.mem_arcs_iff _ _ _ _ hx hy).1 (List.get_mem _ j))
    exact ⟨_, arc_mem (j' := j') (by rwa [hj']) (by rwa [hj'])⟩
  · exact (LinkMarking.isEmpty_marklessLoops hl).elim k

/-- Every tensor factor of the second diagram is matched. -/
theorem exists_mem_matchEnds' (hl' : ∀ l, 0 < m'.loopMarks l) (r' : m'.Position) :
    ∃ r, r' ∈ matchEnds τ r := by
  rcases r' with c' | j' | k
  · obtain ⟨⟨c, i⟩, hc⟩ := κ.surjective (c', outIndex (linkOrientation Y.1 Y.2) c')
    obtain ⟨h1, h2⟩ := out_link c'
    have h3 := h.apply_add c i 1
    rw [hc] at h3
    have h4 : outIndex (linkOrientation X.1 X.2) c = i :=
      outIndex_eq _ _ ((h.out (c, i)).symm.trans (hc ▸ h1))
        ((h.out (c, i + 1)).symm.trans (h3 ▸ h2))
    have h5 := hτ.crossing_mem h c
    rw [h4, hc] at h5
    exact ⟨_, h5⟩
  · obtain ⟨x, hx⟩ := hτ.exists_mem' (m'.linkArcs.get j').1
    obtain ⟨y, hy⟩ := hτ.exists_mem' (m'.linkArcs.get j').2
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 ((hτ.mem_arcs_iff _ _ _ _ hx hy).2 (List.get_mem _ j'))
    exact ⟨_, arc_mem (j := j) (by rwa [hj]) (by rwa [hj])⟩
  · exact (LinkMarking.isEmpty_marklessLoops hl').elim k

/-- A matching of all marks that goes with a correspondence of the ends at the crossings is made by
an isotopy of the plane with that correspondence. -/
theorem isMadeBy {s : Knot.MovieStep X Y} (hs : s.kind = .isotopy) (hd : ∀ d, s.dart d (κ d))
    (hl : ∀ l, 0 < m.loopMarks l) (hl' : ∀ l, 0 < m'.loopMarks l)
    (hm : ∀ x x', x' ∈ τ x →
      DiscMatching.LocationFollows s (m.markLocation x) (m'.markLocation x')) :
    (ofMarks τ).IsMadeBy s := by
  have h1 : ∀ r, matchEnds τ r ≠ none := fun r =>
    Option.ne_none_iff_exists'.2 (hτ.exists_mem_matchEnds h hl r)
  have h2 : ∀ r', (matchEnds τ).symm r' ≠ none := fun r' => by
    obtain ⟨r, hr⟩ := hτ.exists_mem_matchEnds' h hl' r'
    exact Option.ne_none_iff_exists'.2 ⟨r, (matchEnds τ).mem_iff_mem.2 hr⟩
  have h3 : ∀ x, τ x ≠ none := fun x => Option.ne_none_iff_exists'.2 (hτ.exists_mem x)
  have h4 : ∀ x', τ.symm x' ≠ none := fun x' => by
    obtain ⟨x, hx⟩ := hτ.exists_mem' x'
    exact Option.ne_none_iff_exists'.2 ⟨x, τ.mem_iff_mem.2 hx⟩
  have h5 : ∀ {α : Type} {p : α → Prop}, (∀ a, ¬ p a) → Nat.card {a // p a} = 0 := fun hp =>
    Nat.card_eq_zero.2 (.inl ⟨fun a => hp _ a.2⟩)
  refine ⟨hl, hl', fun r r' hr => ?_, fun _ _ r _ hr => absurd hr (h1 r),
    fun _ _ r _ hr => absurd hr (h2 r), hm, fun _ hr => absurd hr (h1 _), ?_⟩
  · have hr' := (mem_matchEnds.1 hr).1
    rcases r with c | j | k
    · obtain rfl := Option.mem_unique hr (hτ.crossing_mem h c)
      refine ⟨congrArg Sum.inl ?_, hr', ?_⟩
      · rw [isPositive_link, isPositive_link, ← h.apply_outIndex, h.isOver]
      · rintro _ _ ⟨⟩ ⟨⟩
        rw [← h.apply_outIndex]
        exact hd _
    · refine ⟨?_, hr', fun _ _ hj => nomatch hj⟩
      rcases r' with c' | j' | k'
      · exact absurd hr'.length_eq (by simp [LinkMarking.ends])
      · rfl
      · exact (LinkMarking.isEmpty_marklessLoops hl').elim k'
    · exact (LinkMarking.isEmpty_marklessLoops hl).elim k
  · rw [hs]
    exact ⟨⟨h5 fun _ => h1 _, h5 fun _ => h1 _, h5 h3⟩, h5 fun _ => h2 _, h5 fun _ => h2 _, h5 h4⟩

end IsCarried

end FurtherTheorems.TangleCobordism
