/-
Edges of a Khovanov functor to the Burnside category that create or absorb a circle.
-/
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.CubeChains.EdgePair

/-!
# Edges of a Khovanov functor that pair generators

Let `F` be a functor from the cube of a diagram code `D` to the Burnside category which has the
values of a Khovanov functor on the vertices and on the edges: bijections `e` from its values at
the vertices to sets of labellings of the circles, and along the edge from a state with the
`1`-smoothing at a crossing `c` to the state `s` with the `0`-smoothing exactly one element
between two generators when one occurs in the Khovanov differential of the other.

When the change at `c` merges the two circles of `s` through the two strands at `c`, the
correspondence of the edge is a bijection from all generators over the upper state to the
generators over `s` in which the circle through a chosen strand carries the label `1`; when it
cuts a circle, it is a bijection from the generators over the upper state in which the part
through the chosen strand carries the label `x` to all generators over `s`.  These are the
pairs of generators that are cancelled in the proof that the Khovanov stable homotopy type is
invariant under the Reidemeister moves.  The file also records that an element of the
correspondence of an edge does not change the label of a circle away from the crossing.

## Main results

* `KhovanovB.BurnsideEdgePair.edge_of_mem`: an element of the correspondence of an edge relates
  the labellings of its target and of its source by the edge relation `CubeChains.Edge`.
* `KhovanovB.BurnsideEdgePair.existsUnique_target_eq_of_merge`,
  `KhovanovB.BurnsideEdgePair.existsUnique_source_eq_of_merge`,
  `KhovanovB.BurnsideEdgePair.existsUnique_source_eq_of_split`,
  `KhovanovB.BurnsideEdgePair.existsUnique_target_eq_of_split`: the bijections along a merge and
  along a split.
* `KhovanovB.BurnsideEdgePair.existsUnique_mem_of_merge`,
  `KhovanovB.BurnsideEdgePair.existsUnique_mem_of_split`: the same as bijections between two
  families of generators, in the form in which cancellation consumes them.
* `KhovanovB.BurnsideEdgePair.label_eq_of_mem`: labels of circles away from the crossing.
* `KhovanovB.BurnsideEdgePair.qDegree_mem_iff`: the condition on the quantum grading that cuts
  out the generators of a Khovanov functor is inherited along the differential, both ways.
-/

open CategoryTheory

namespace KhovanovB

namespace BurnsideEdgePair

open Diagram CubeChains Function

variable {D : PD}

variable {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}}

section Edges

variable
  (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
    ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
        ⟨⟨s⟩⟩)
      (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
      Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
        if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
        else 1)
  {s : D.State} {c : D.Crossing} (hc : s c = false)
  (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)

include hedge hc

/-- **Elements of an edge.**  An element of the correspondence of an edge relates the
labelling of its target to the labelling of its source by the edge relation on labellings,
marked at the arcs through two opposite darts of the crossing. -/
theorem edge_of_mem (t : (F.map f).carrier) (k : ZMod 4) :
    Edge (D.circleOf s) (D.circleOf (Function.update s c true)) (D.edgeOf (c, k))
      (D.edgeOf (c, k + 2)) ((e s ((F.map f).target t)).1 ∘ D.circleOf s)
      ((e _ ((F.map f).source t)).1 ∘ D.circleOf (Function.update s c true)) :=
  (BurnsideBridge.incidence_ne_zero_iff_edge D.isPlanar s c hc k _ _).1
    (incidence_ne_zero_of_edges hedge hc rfl f t)

/-- An element of the correspondence of an edge does not change the label of a circle that does
not pass through the crossing. -/
theorem label_eq_of_mem (t : (F.map f).carrier) (d : D.Dart)
    (h0 : D.dartCircle s d ≠ D.dartCircle s (c, 0))
    (h2 : D.dartCircle s d ≠ D.dartCircle s (c, 2)) :
    (e _ ((F.map f).source t)).1 (D.dartCircle (Function.update s c true) d) =
      (e s ((F.map f).target t)).1 (D.dartCircle s d) :=
  (edge_of_mem hedge hc f t 0).off (z := D.edgeOf d) h0 h2

/-- Two elements of the correspondence of an edge whose sources carry the same labelling and
whose targets carry the same labelling are equal. -/
theorem eq_of_label_eq {t t' : (F.map f).carrier}
    (hs : (e _ ((F.map f).source t)).1 = (e _ ((F.map f).source t')).1)
    (ht : (e s ((F.map f).target t)).1 = (e s ((F.map f).target t')).1) : t = t' :=
  eq_of_edges hedge hc rfl f ((e _).injective (Subtype.ext hs)) ((e s).injective (Subtype.ext ht))

variable
  (hP : ∀ (s : D.State) (c : D.Crossing) (l : D.Circle s → Bool)
    (l' : D.Circle (Function.update s c true) → Bool), s c = false →
    incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ ≠ 0 →
      (P s l ↔ P (Function.update s c true) l'))

include hP

/-- A labelling that occurs in the Khovanov differential of the labelling of a generator `y`
is the labelling of the source of an element with target `y`. -/
theorem exists_target_eq_of_edge (k : ZMod 4) (y : (F.obj ⟨⟨s⟩⟩).carrier)
    (l' : D.Circle (Function.update s c true) → Bool)
    (h : Edge (D.circleOf s) (D.circleOf (Function.update s c true)) (D.edgeOf (c, k))
      (D.edgeOf (c, k + 2)) ((e s y).1 ∘ D.circleOf s)
      (l' ∘ D.circleOf (Function.update s c true))) :
    ∃ t : (F.map f).carrier, (F.map f).target t = y ∧ (e _ ((F.map f).source t)).1 = l' := by
  have hinc := (BurnsideBridge.incidence_ne_zero_iff_edge D.isPlanar s c hc k _ _).2 h
  have hl' : P (Function.update s c true) l' := (hP s c _ l' hc hinc).1 (e s y).2
  have hcard := hedge s c hc f ((e _).symm ⟨l', hl'⟩) y
  rw [Equiv.apply_symm_apply, if_neg hinc] at hcard
  have hne : Nonempty {t : (F.map f).carrier //
      (F.map f).source t = (e _).symm ⟨l', hl'⟩ ∧ (F.map f).target t = y} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Nat.card_of_isEmpty] at hcard
    exact absurd hcard (by decide)
  obtain ⟨t, h1, h2⟩ := hne
  exact ⟨t, h2, by rw [h1, Equiv.apply_symm_apply]⟩

/-- A labelling in whose Khovanov differential the labelling of a generator `x` occurs is the
labelling of the target of an element with source `x`. -/
theorem exists_source_eq_of_edge (k : ZMod 4)
    (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (l : D.Circle s → Bool)
    (h : Edge (D.circleOf s) (D.circleOf (Function.update s c true)) (D.edgeOf (c, k))
      (D.edgeOf (c, k + 2)) (l ∘ D.circleOf s)
      ((e _ x).1 ∘ D.circleOf (Function.update s c true))) :
    ∃ t : (F.map f).carrier, (F.map f).source t = x ∧ (e s ((F.map f).target t)).1 = l := by
  have hinc := (BurnsideBridge.incidence_ne_zero_iff_edge D.isPlanar s c hc k _ _).2 h
  have hl : P s l := (hP s c l _ hc hinc).2 (e _ x).2
  have hcard := hedge s c hc f x ((e s).symm ⟨l, hl⟩)
  rw [Equiv.apply_symm_apply, if_neg hinc] at hcard
  have hne : Nonempty {t : (F.map f).carrier //
      (F.map f).source t = x ∧ (F.map f).target t = (e s).symm ⟨l, hl⟩} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Nat.card_of_isEmpty] at hcard
    exact absurd hcard (by decide)
  obtain ⟨t, h1, h2⟩ := hne
  exact ⟨t, h1, by rw [h2, Equiv.apply_symm_apply]⟩

/-- **A merge, from the lower state.**  If the change at the crossing `c` merges the circles of
the state `s` through the darts `(c, k)` and `(c, k + 2)`, a generator over `s` in which the
circle through `(c, k)` carries the label `1` is the target of exactly one element of the
correspondence of the edge. -/
theorem existsUnique_target_eq_of_merge (k : ZMod 4)
    (hne : D.dartCircle s (c, k) ≠ D.dartCircle s (c, k + 2)) (y : (F.obj ⟨⟨s⟩⟩).carrier)
    (hy : (e s y).1 (D.dartCircle s (c, k)) = false) :
    ∃! t : (F.map f).carrier, (F.map f).target t = y := by
  have R := (D.isPlanar.mergeOrSplit_dart s c hc k).merge hne
  obtain ⟨l', hl', huniq⟩ := Edge.existsUnique_comp_of_merge (D.circleOf_surjective _) R
    (e s y).1 hy
  obtain ⟨t, ht, hts⟩ := exists_target_eq_of_edge hedge hc f hP k y l' hl'
  refine ⟨t, ht, fun t' ht' => eq_of_label_eq hedge hc f ?_ (by rw [ht, ht'])⟩
  rw [hts]
  refine huniq _ ?_
  have h' := edge_of_mem hedge hc f t' k
  rwa [ht'] at h'

/-- **A merge, from the upper state.**  If the change at the crossing `c` merges the circles of
the state `s` through the darts `(c, k)` and `(c, k + 2)`, a generator over the upper state is
the source of exactly one element of the correspondence of the edge whose target carries the
label `1` on the circle through `(c, k)`. -/
theorem existsUnique_source_eq_of_merge (k : ZMod 4)
    (hne : D.dartCircle s (c, k) ≠ D.dartCircle s (c, k + 2))
    (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) :
    ∃! t : (F.map f).carrier, (F.map f).source t = x ∧
      (e s ((F.map f).target t)).1 (D.dartCircle s (c, k)) = false := by
  have R := (D.isPlanar.mergeOrSplit_dart s c hc k).merge hne
  obtain ⟨l, hl, huniq⟩ := Edge.existsUnique_comp_left_of_merge (D.circleOf_surjective _) R
    (e _ x).1
  obtain ⟨t, ht, htt⟩ := exists_source_eq_of_edge hedge hc f hP k x l hl.2
  refine ⟨t, ⟨ht, by rw [htt]; exact hl.1⟩, fun t' ht' => eq_of_label_eq hedge hc f
    (by rw [ht, ht'.1]) ?_⟩
  rw [htt]
  refine huniq _ ⟨ht'.2, ?_⟩
  have h' := edge_of_mem hedge hc f t' k
  rwa [ht'.1] at h'

/-- **A split, from the upper state.**  If the change at the crossing `c` cuts a circle of the
state `s` into the circles through the darts `(c, k)` and `(c, k + 2)`, a generator over the
upper state in which the circle through `(c, k)` carries the label `x` is the source of exactly
one element of the correspondence of the edge. -/
theorem existsUnique_source_eq_of_split (k : ZMod 4)
    (hne : D.dartCircle (Function.update s c true) (c, k) ≠
      D.dartCircle (Function.update s c true) (c, k + 2))
    (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier)
    (hx : (e _ x).1 (D.dartCircle (Function.update s c true) (c, k)) = true) :
    ∃! t : (F.map f).carrier, (F.map f).source t = x := by
  have R := (D.isPlanar.mergeOrSplit_dart s c hc k).resolve_left fun h => hne h.2.1
  obtain ⟨l, hl, huniq⟩ := Edge.existsUnique_comp_left_of_split (D.circleOf_surjective _) R
    (e _ x).1 hx
  obtain ⟨t, ht, htt⟩ := exists_source_eq_of_edge hedge hc f hP k x l hl
  refine ⟨t, ht, fun t' ht' => eq_of_label_eq hedge hc f (by rw [ht, ht']) ?_⟩
  rw [htt]
  refine huniq _ ?_
  have h' := edge_of_mem hedge hc f t' k
  rwa [ht'] at h'

/-- **A split, from the lower state.**  If the change at the crossing `c` cuts a circle of the
state `s` into the circles through the darts `(c, k)` and `(c, k + 2)`, a generator over `s` is
the target of exactly one element of the correspondence of the edge whose source carries the
label `x` on the circle through `(c, k)`. -/
theorem existsUnique_target_eq_of_split (k : ZMod 4)
    (hne : D.dartCircle (Function.update s c true) (c, k) ≠
      D.dartCircle (Function.update s c true) (c, k + 2))
    (y : (F.obj ⟨⟨s⟩⟩).carrier) :
    ∃! t : (F.map f).carrier, (F.map f).target t = y ∧
      (e _ ((F.map f).source t)).1 (D.dartCircle (Function.update s c true) (c, k)) = true := by
  have R := (D.isPlanar.mergeOrSplit_dart s c hc k).resolve_left fun h => hne h.2.1
  obtain ⟨l', hl', huniq⟩ := Edge.existsUnique_comp_of_split (D.circleOf_surjective _) R
    (e s y).1
  obtain ⟨t, ht, hts⟩ := exists_target_eq_of_edge hedge hc f hP k y l' hl'.2
  refine ⟨t, ⟨ht, by rw [hts]; exact hl'.1⟩, fun t' ht' => eq_of_label_eq hedge hc f ?_
    (by rw [ht, ht'.1])⟩
  rw [hts]
  refine huniq _ ⟨ht'.2, ?_⟩
  have h' := edge_of_mem hedge hc f t' k
  rwa [ht'.1] at h'

/-- **The pairing along a merge.**  Let the change at the crossing `c` merge the circles of
the state `s` through the darts `(c, k)` and `(c, k + 2)`, let `Q` be the set of the generators
over `s` in which the circle through `(c, k)` carries the label `1`, and `Q'` the set of all
generators over the upper state.  Then the correspondence of the edge restricts to a bijection
between `Q'` and `Q`: every element of `Q'` is the source of exactly one element with target
in `Q`, and every element of `Q` is the target of exactly one element with source in `Q'`. -/
theorem existsUnique_mem_of_merge (k : ZMod 4)
    (hne : D.dartCircle s (c, k) ≠ D.dartCircle s (c, k + 2))
    {Q : Set (F.obj ⟨⟨s⟩⟩).carrier} {Q' : Set (F.obj ⟨⟨Function.update s c true⟩⟩).carrier}
    (hQ : ∀ y, y ∈ Q ↔ (e s y).1 (D.dartCircle s (c, k)) = false) (hQ' : ∀ x, x ∈ Q') :
    (∀ x ∈ Q', ∃! t : (F.map f).carrier, (F.map f).source t = x ∧ (F.map f).target t ∈ Q) ∧
      ∀ y ∈ Q, ∃! t : (F.map f).carrier, (F.map f).target t = y ∧ (F.map f).source t ∈ Q' := by
  refine ⟨fun x _ => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht, huniq⟩ := existsUnique_source_eq_of_merge hedge hc f hP k hne x
    exact ⟨t, ⟨ht.1, (hQ _).2 ht.2⟩, fun t' ht' => huniq t' ⟨ht'.1, (hQ _).1 ht'.2⟩⟩
  · obtain ⟨t, ht, huniq⟩ := existsUnique_target_eq_of_merge hedge hc f hP k hne y ((hQ y).1 hy)
    exact ⟨t, ⟨ht, hQ' _⟩, fun t' ht' => huniq t' ht'.1⟩

/-- **The pairing along a split.**  Let the change at the crossing `c` cut a circle of the
state `s` into the circles through the darts `(c, k)` and `(c, k + 2)`, let `Q'` be the set of
the generators over the upper state in which the circle through `(c, k)` carries the label `x`,
and `Q` the set of all generators over `s`.  Then the correspondence of the edge restricts to a
bijection between `Q'` and `Q`: every element of `Q'` is the source of exactly one element with
target in `Q`, and every element of `Q` is the target of exactly one element with source in
`Q'`. -/
theorem existsUnique_mem_of_split (k : ZMod 4)
    (hne : D.dartCircle (Function.update s c true) (c, k) ≠
      D.dartCircle (Function.update s c true) (c, k + 2))
    {Q : Set (F.obj ⟨⟨s⟩⟩).carrier} {Q' : Set (F.obj ⟨⟨Function.update s c true⟩⟩).carrier}
    (hQ : ∀ y, y ∈ Q)
    (hQ' : ∀ x, x ∈ Q' ↔ (e _ x).1 (D.dartCircle (Function.update s c true) (c, k)) = true) :
    (∀ x ∈ Q', ∃! t : (F.map f).carrier, (F.map f).source t = x ∧ (F.map f).target t ∈ Q) ∧
      ∀ y ∈ Q, ∃! t : (F.map f).carrier, (F.map f).target t = y ∧ (F.map f).source t ∈ Q' := by
  refine ⟨fun x hx => ?_, fun y _ => ?_⟩
  · obtain ⟨t, ht, huniq⟩ := existsUnique_source_eq_of_split hedge hc f hP k hne x ((hQ' x).1 hx)
    exact ⟨t, ⟨ht, hQ _⟩, fun t' ht' => huniq t' ht'.1⟩
  · obtain ⟨t, ht, huniq⟩ := existsUnique_target_eq_of_split hedge hc f hP k hne y
    exact ⟨t, ⟨ht.1, (hQ' _).2 ht.2⟩, fun t' ht' => huniq t' ⟨ht'.1, (hQ' _).1 ht'.2⟩⟩

end Edges

/-- The Khovanov differential preserves the quantum grading: along an edge of the cube, the
labellings at its two ends that occur in each other's differential have their quantum gradings,
shifted by the numbers of positive and negative crossings, in a set `J` together. -/
theorem qDegree_mem_iff (o : D.Orientation) (J : Set ℤ) (s : D.State) (c : D.Crossing)
    (l : D.Circle s → Bool) (l' : D.Circle (Function.update s c true) → Bool)
    (h : incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ ≠ 0) :
    ((EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J ↔
      (EnhancedState.mk (Function.update s c true) l').qDegree +
          (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J) := by
  rw [(incidence_ne_zero D.isPlanar h).2]

end BurnsideEdgePair

end KhovanovB
