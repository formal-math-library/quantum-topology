/-
Every mark of a marked diagram away from its end points lies on an arc or next to a crossing.
-/
import Canon.Lemmas.KhovanovRozansky.Marking

/-!
# Marks, arcs and crossings

A mark of a marked oriented tangle diagram that is not an end point of the diagram is an end of
one of the arcs into which the marks cut the diagram, or it is the mark next to a crossing along
one of the four strands at the crossing.
-/

namespace KhovanovRozansky

variable {a b : ℕ}

/-- In a list with at least two elements every element is the first or the second member of a
pair of consecutive elements. -/
theorem exists_mem_zip_tail {α : Type*} :
    ∀ (l : List α), 2 ≤ l.length → ∀ x ∈ l, ∃ p ∈ l.zip l.tail, x = p.1 ∨ x = p.2
  | [], h, _, _ => by simp at h
  | [_], h, _, _ => by simp at h
  | [y, z], _, x, hx => by
    refine ⟨(y, z), by simp, ?_⟩
    simpa using hx
  | y :: z :: w :: t, _, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨(x, z), by simp, Or.inl rfl⟩
    · obtain ⟨p, hp, hxp⟩ := exists_mem_zip_tail (z :: w :: t) (by simp) x hx
      exact ⟨p, by simpa using Or.inr (by simpa using hp), hxp⟩

/-- Every dart of a diagram is in the list of all darts. -/
theorem mem_allDarts (D : TangleB.PD a b) (d : D.Dart) : d ∈ allDarts D := by
  unfold allDarts
  rcases d with ⟨c, k⟩ | i | j
  · refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [List.mem_flatten]
    refine ⟨_, (List.mem_ofFn' _ _).2 ⟨c, rfl⟩, ?_⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
    rcases hk with rfl | rfl | rfl | rfl <;> simp
  · exact List.mem_append_left _ (List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩))
  · exact List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)

namespace Marking

variable {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)

/-- The arcs of an oriented segment are arcs of the diagram. -/
theorem arcsAt_subset_arcs (d : D.Dart) : m.arcsAt o d ⊆ m.arcs o := by
  intro p hp
  unfold arcs
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨d, mem_allDarts D d, hp⟩)

/-- A mark on an oriented segment is an end of an arc of the segment, or it is the only mark of
the segment; the segment then starts or ends at a crossing, and the mark is the mark next to
this crossing. -/
theorem exists_arc_or_nearMark_of_mem_arcMarks (e : {d : D.Dart // o.out d = true})
    (k : m.Mark o) (hk : k ∈ m.arcMarks o e) :
    (∃ p ∈ m.arcs o, k = p.1 ∨ k = p.2) ∨
      ∃ c : D.Crossing, ∃ j : ZMod 4, k = m.nearMark o (Sum.inl (c, j)) := by
  by_cases hlen : 2 ≤ (m.arcMarks o e).length
  · left
    obtain ⟨p, hp, hkp⟩ := exists_mem_zip_tail _ hlen k hk
    refine ⟨p, m.arcsAt_subset_arcs o e.1 ?_, hkp⟩
    unfold arcsAt
    rw [dif_pos e.2]
    exact hp
  · right
    have hone : m.arcMarks o e = [k] := by
      rcases hl : m.arcMarks o e with _ | ⟨y, _ | ⟨z, t⟩⟩
      · exact absurd hl (m.arcMarks_ne_nil o e)
      · rw [hl] at hk
        rw [List.mem_singleton.1 hk]
      · rw [hl] at hlen
        simp at hlen
    have hfirst : m.firstMark o e = k := by
      unfold firstMark
      simp only [hone, List.head_cons]
    have hlast : m.lastMark o e = k := by
      unfold lastMark
      simp only [hone, List.getLast_singleton]
    obtain ⟨d, hd⟩ := e
    rcases d with ⟨c, j⟩ | p
    · exact ⟨c, j, by rw [← hfirst, ← m.nearMark_start o ⟨Sum.inl (c, j), hd⟩]⟩
    · rcases hedge : D.edge (Sum.inr p) with ⟨c, j⟩ | q
      · refine ⟨c, j, ?_⟩
        rw [← hlast, ← m.nearMark_edge o ⟨Sum.inr p, hd⟩, hedge]
      · exfalso
        have h2 := m.arcMarks_of_edge o ⟨Sum.inr p, hd⟩ q hedge
        rw [hone] at h2
        have := congrArg List.length h2
        simp at this

/-- A mark that is not an end point of the diagram is the start or the end of an arc, or the mark
next to a crossing on one of the four strands at that crossing. -/
theorem exists_arc_or_nearMark (k : m.Mark o) (hk : k ∉ Set.range (m.boundaryMark o)) :
    (∃ p ∈ m.arcs o, k = p.1 ∨ k = p.2) ∨
      ∃ c : D.Crossing, ∃ j : ZMod 4, k = m.nearMark o (Sum.inl (c, j)) := by
  rcases k with p | ⟨e, r⟩ | ⟨l, r⟩
  · exact absurd ⟨p, rfl⟩ hk
  · refine m.exists_arc_or_nearMark_of_mem_arcMarks o e _ ?_
    unfold arcMarks
    exact List.mem_append_left _ (List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨r, rfl⟩))
  · left
    refine ⟨(m.loopMark o l r, m.loopMark o l (finRotate _ r)), ?_, Or.inl rfl⟩
    unfold arcs
    refine List.mem_append_right _ (List.mem_flatten.2 ⟨m.loopArcs o l, ?_, ?_⟩)
    · exact (List.mem_ofFn' _ _).2 ⟨l, rfl⟩
    · unfold loopArcs
      exact (List.mem_ofFn' _ _).2 ⟨r, rfl⟩

end Marking

end KhovanovRozansky
