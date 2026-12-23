import Canon.KhovanovRozansky.CobordismMap

/-!
# Two markings of a link diagram that differ by one mark

Two markings of one link diagram may differ by one mark alone, which one of them has inside an arc
of the other.  They agree outside a disc around this mark: the first has there one arc, the second
the mark and the two arcs between it and the ends of that arc.

## Main definitions

* `FurtherTheorems.TangleCobordism.AddsMark`.
-/

namespace FurtherTheorems.TangleCobordism

open KhovanovRozansky

/-- The second marking of a link diagram has one mark more than the first: a mark `x` inside the
arc `a`, which it divides into the arcs `b` and `b'`.  Everything else is matched, crossings with
themselves and marks with marks on the same segment or closed component.  The two ends of `a` may be
the same mark. -/
structure AddsMark {X : Σ P : Diagram.PD, P.Orientation} (L : DiscMatching X X)
    (a : Fin L.marking.linkArcs.length) (b b' : Fin L.marking'.linkArcs.length)
    (x : L.marking'.MarkVar) : Prop where
  loopMarks_pos : ∀ l, 0 < L.marking.loopMarks l
  loopMarks_pos' : ∀ l, 0 < L.marking'.loopMarks l
  matched : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
    List.Forall₂ (fun y y' => y' ∈ L.marks y) (L.marking.ends r) (L.marking'.ends r')
  crossing_eq : ∀ c c', Sum.inl c' ∈ L.positions (.inl c) → c' = c
  location_eq : ∀ y y', y' ∈ L.marks y → L.marking'.markLocation y' = L.marking.markLocation y
  marks_ne_none : ∀ y, L.marks y ≠ none
  marks_symm_eq_none_iff : ∀ y, L.marks.symm y = none ↔ y = x
  positions_eq_none_iff : ∀ r, L.positions r = none ↔ r = .inr (.inl a)
  positions_symm_eq_none_iff : ∀ r,
    L.positions.symm r = none ↔ r = .inr (.inl b) ∨ r = .inr (.inl b')
  fst_mem : (L.marking'.linkArcs.get b).1 ∈ L.marks (L.marking.linkArcs.get a).1
  snd_eq : (L.marking'.linkArcs.get b).2 = x
  fst_eq : (L.marking'.linkArcs.get b').1 = x
  snd_mem : (L.marking'.linkArcs.get b').2 ∈ L.marks (L.marking.linkArcs.get a).2

end FurtherTheorems.TangleCobordism
