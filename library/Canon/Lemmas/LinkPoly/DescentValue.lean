/-
The value of an oriented link diagram computed by switching its crossings towards a descending
diagram: definitions.
-/
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Diagram.Skein
import Canon.Lemmas.Diagram.ResolveInduced
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.Lemmas.Diagram.TriangleWrithe
import Mathlib.Algebra.Ring.Units

/-!
# Switching the crossings of a diagram towards a descending diagram

A function `t` on the darts of an oriented diagram gives a time to every passage of a strand
through a crossing: the passage is named by the dart at which the strand arrives.  A crossing is
*bad* for `t` when its under passage is earlier than its over passage.  Switching the bad crossings
one after the other, and adding at each switch the term of the skein relation
`a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` in which the smoothed diagram is evaluated by a given function
`Q`, ends at a diagram without bad crossings, which gets the value `δ ^ (c - 1)` where `c` is its
number of components.  The result is `LinkPoly.Descent.descentValue`.

The times for which a diagram without bad crossings is a diagram of a trivial link are the
*markings* (`LinkPoly.Descent.IsMarking`): along every component the times increase from a first
passage to a last one, and the components occupy disjoint intervals of time.

Feeding the computation with its own values on the diagrams with one crossing less, for a chosen
marking of every diagram, defines `LinkPoly.Descent.homflyValue`.

## Main definitions

* `LinkPoly.Descent.nextPass`: the permutation of the darts which sends a dart at which a strand
  arrives to the dart at which the same strand arrives next.
* `LinkPoly.Descent.IsMarking`, `LinkPoly.Descent.IsBad`, `LinkPoly.Descent.badSet`.
* `LinkPoly.Descent.switched`, `LinkPoly.Descent.smoothed`, `LinkPoly.Descent.flipped`: an
  oriented diagram with one crossing changed, with one crossing replaced by the smoothing that
  respects the orientation, and with a strand moved across a triangle.
* `LinkPoly.Descent.descentValue`, `LinkPoly.Descent.homflyLevel`, `LinkPoly.Descent.homflyValue`.
-/

namespace LinkPoly

namespace Descent

open Diagram

/-- The next passage of a strand: from a dart at which a strand arrives at a crossing, cross the
crossing and follow the arc to the dart at which the strand arrives at the next crossing. -/
def nextPass (D : PD) : Equiv.Perm D.Dart := D.edgePerm * D.oppPerm

/-- The next passage is reached through the opposite dart and its arc. -/
theorem nextPass_apply (D : PD) (d : D.Dart) : nextPass D d = D.edge (D.opp d) := rfl

/-- A strand that arrives at a dart arrives at the dart of its next passage. -/
theorem out_nextPass {D : PD} (o : D.Orientation) (d : D.Dart) :
    o.out (nextPass D d) = o.out d := by
  rw [nextPass_apply, o.out_edge, o.out_opp, Bool.not_not]

/-- The function `t` on the darts is a marking of the oriented diagram `X`: read at the darts at
which strands arrive, it gives different times to different passages; along every component the
time increases from each passage to the next, except from the last passage of the component to
its first; and the passages of one component are all earlier or all later than those of another
component. -/
structure IsMarking (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) : Prop where
  /-- Different passages have different times. -/
  injective : ∀ i j, X.2.out i = false → X.2.out j = false → t i = t j → i = j
  /-- The time increases from a passage to the next one, or falls from the last passage of the
  component to the first. -/
  step : ∀ i, X.2.out i = false → t i < t (nextPass X.1 i) ∨
    ∀ j, (nextPass X.1).SameCycle i j → t (nextPass X.1 i) ≤ t j ∧ t j ≤ t i
  /-- Two components occupy disjoint intervals of time. -/
  separated : ∀ i j, X.2.out i = false → X.2.out j = false → ¬ (nextPass X.1).SameCycle i j →
    t i < t j → ∀ i' j', (nextPass X.1).SameCycle i i' → (nextPass X.1).SameCycle j j' →
      t i' < t j'

/-- The crossing `c` is bad for the times `t`: its under passage is earlier than its over
passage. -/
def IsBad (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) (c : X.1.Crossing) : Prop :=
  ∃ i j : ZMod 4, X.2.out (c, i) = false ∧ X.2.out (c, j) = false ∧ X.1.isOver (c, i) = true ∧
    X.1.isOver (c, j) = false ∧ t (c, j) < t (c, i)

instance (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) (c : X.1.Crossing) :
    Decidable (IsBad X t c) := by
  unfold IsBad; infer_instance

/-- The set of the bad crossings. -/
def badSet (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) : Finset X.1.Crossing :=
  Finset.univ.filter (IsBad X t)

theorem mem_badSet {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} {c : X.1.Crossing} :
    c ∈ badSet X t ↔ IsBad X t c := by
  simp [badSet]

/-- The oriented diagram `X` with the crossing `c` changed.  It is written out field by field so
that its crossings and darts are visibly those of `X`. -/
@[reducible]
def switched (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) : Σ D : PD, D.Orientation :=
  ⟨{ numCrossings := X.1.numCrossings
     edge := X.1.edge
     edge_edge := X.1.edge_edge
     edge_ne := X.1.edge_ne
     isOver := fun d => if d.1 = c then !X.1.isOver d else X.1.isOver d
     isOver_rot := (X.1.crossingChange c).isOver_rot
     loops := X.1.loops },
    ⟨X.2.out, X.2.out_edge, X.2.out_opp, X.2.loopDir⟩⟩

/-- The switched diagram is the diagram with the crossing changed, with the same directions. -/
theorem switched_eq (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    switched X c = ⟨X.1.crossingChange c, X.2.crossingChange c⟩ := rfl

/-- The oriented diagram `X` with the crossing `c` replaced by the smoothing that respects the
orientation, with an induced orientation. -/
noncomputable def smoothed (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    Σ D : PD, D.Orientation :=
  ⟨X.1.resolve c (X.1.orientedState X.2 c), Classical.choose (X.1.exists_isInduced X.2 c)⟩

theorem smoothed_fst (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    (smoothed X c).1 = X.1.resolve c (X.1.orientedState X.2 c) := rfl

/-- The orientation of the smoothed diagram is induced. -/
theorem isInduced_smoothed (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    X.2.IsInduced c (X.1.orientedState X.2 c) (smoothed X c).2 :=
  Classical.choose_spec (X.1.exists_isInduced X.2 c)

/-- The oriented diagram `X` with a strand moved across the triangle with corners at the darts
`a`, `b`, `c`, with the same directions on the darts. -/
@[reducible]
def flipped (X : Σ D : PD, D.Orientation) {a b c : X.1.Dart} (h₁ : X.1.edge (X.1.rot a) = b)
    (h₂ : X.1.edge (X.1.rot b) = c) (h₃ : X.1.edge (X.1.rot c) = a) : Σ D : PD, D.Orientation :=
  ⟨X.1.flipTriangle a b c,
    ⟨X.2.out, fun d => by
      rcases X.1.flipTriangle_edge_cases a b c with h | h
      · rw [h]
        exact X.2.out_conj (X.1.trianglePerm a b c) (X.2.out_trianglePerm h₁ h₂ h₃) d
      · rw [h]
        exact X.2.out_edge d, X.2.out_opp, X.2.loopDir⟩⟩

/-- Two darts of one crossing at which strands arrive and which carry the same label are
equal. -/
theorem eq_of_out_of_isOver {D : PD} (o : D.Orientation) (c : D.Crossing) {i j : ZMod 4}
    (hi : o.out (c, i) = false) (hj : o.out (c, j) = false)
    (h : D.isOver (c, i) = D.isOver (c, j)) : i = j := by
  have key : ∀ i j : ZMod 4, i = j ∨ i = j + 1 ∨ i = j + 2 ∨ j = i + 1 := by decide
  rcases key i j with rfl | rfl | rfl | rfl
  · rfl
  · rw [D.isOver_rot] at h
    cases hq : D.isOver (c, j) <;> simp [hq] at h
  · have := o.out_opp (c, j)
    rw [hj] at this
    exact absurd (hi.symm.trans this) (by simp)
  · rw [D.isOver_rot] at h
    cases hq : D.isOver (c, i) <;> simp [hq] at h

/-- A crossing change turns a bad crossing into a crossing that is not bad. -/
theorem not_isBad_switched_self {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    {c : X.1.Crossing} (h : IsBad X t c) : ¬ IsBad (switched X c) t c := by
  obtain ⟨i, j, hi, hj, hio, hju, hlt⟩ := h
  rintro ⟨i', j', hi', hj', hio', hju', hlt'⟩
  have e1 : (switched X c).1.isOver (c, i') = !X.1.isOver (c, i') := if_pos rfl
  have e2 : (switched X c).1.isOver (c, j') = !X.1.isOver (c, j') := if_pos rfl
  have h1 : X.1.isOver (c, i') = false := by
    have := e1.symm.trans hio'
    cases hq : X.1.isOver (c, i') <;> simp [hq] at this ⊢
  have h2 : X.1.isOver (c, j') = true := by
    have := e2.symm.trans hju'
    cases hq : X.1.isOver (c, j') <;> simp [hq] at this ⊢
  obtain rfl : i' = j := eq_of_out_of_isOver X.2 c hi' hj (h1.trans hju.symm)
  obtain rfl : j' = i := eq_of_out_of_isOver X.2 c hj' hi (h2.trans hio.symm)
  exact absurd hlt (not_lt.mpr hlt'.le)

/-- A crossing change does not alter which of the other crossings are bad. -/
theorem isBad_switched_of_ne {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    {c c' : X.1.Crossing} (h : c' ≠ c) : IsBad (switched X c) t c' ↔ IsBad X t c' := by
  have e : ∀ i, (switched X c).1.isOver (c', i) = X.1.isOver (c', i) := fun i => if_neg h
  constructor
  · rintro ⟨i, j, hi, hj, hio, hju, hlt⟩
    exact ⟨i, j, hi, hj, (e i).symm.trans hio, (e j).symm.trans hju, hlt⟩
  · rintro ⟨i, j, hi, hj, hio, hju, hlt⟩
    exact ⟨i, j, hi, hj, (e i).trans hio, (e j).trans hju, hlt⟩

/-- Changing a bad crossing removes it from the set of bad crossings. -/
theorem badSet_switched {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} {c : X.1.Crossing}
    (h : IsBad X t c) : badSet (switched X c) t = (badSet X t).erase c := by
  ext c'
  rw [mem_badSet, Finset.mem_erase, mem_badSet]
  by_cases hc : c' = c
  · rw [hc]
    exact ⟨fun h' => absurd h' (not_isBad_switched_self h), fun h' => absurd rfl h'.1⟩
  · exact ⟨fun h' => ⟨hc, (isBad_switched_of_ne (X := X) (t := t) (c := c) (c' := c') hc).mp h'⟩,
      fun h' => (isBad_switched_of_ne (X := X) (t := t) (c := c) (c' := c') hc).mpr h'.2⟩

/-- Changing a bad crossing lowers the number of bad crossings. -/
theorem card_badSet_switched {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} {c : X.1.Crossing}
    (h : IsBad X t c) : (badSet (switched X c) t).card < (badSet X t).card := by
  rw [badSet_switched h]
  exact Finset.card_erase_lt_of_mem (mem_badSet.mpr h)

variable {R : Type*} [CommRing R]

/-- The value of the oriented diagram `X` computed with the times `t`: if no crossing is bad, it
is `δ ^ (c - 1)` for a diagram with `c` components; otherwise the first bad crossing, of sign
`ε`, is switched, and the value is `a ^ (-2 ε)` times the value of the switched diagram plus
`ε a ^ (-ε) z` times the value that the function `Q` gives to the smoothed diagram. -/
noncomputable def descentValue (a : Rˣ) (z δ : R) (Q : (Σ D : PD, D.Orientation) → R) :
    (X : Σ D : PD, D.Orientation) → (X.1.Dart → ℕ) → R
  | X, t =>
    if h : (badSet X t).Nonempty then
      ((a ^ (-2 * X.1.sign X.2 ((badSet X t).min' h)) : Rˣ) : R) *
          descentValue a z δ Q (switched X ((badSet X t).min' h)) t +
        (X.1.sign X.2 ((badSet X t).min' h) : R) *
          ((a ^ (-X.1.sign X.2 ((badSet X t).min' h)) : Rˣ) : R) * z *
          Q (smoothed X ((badSet X t).min' h))
    else δ ^ (X.1.numComponentsB - 1)
termination_by X t => (badSet X t).card
decreasing_by exact card_badSet_switched (mem_badSet.mp (Finset.min'_mem _ h))

/-- The value of a diagram without bad crossings. -/
theorem descentValue_of_empty (a : Rˣ) (z δ : R) (Q : (Σ D : PD, D.Orientation) → R)
    (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) (h : badSet X t = ∅) :
    descentValue a z δ Q X t = δ ^ (X.1.numComponentsB - 1) := by
  rw [descentValue, dif_neg (by rw [h]; exact Finset.not_nonempty_empty)]

/-- The value of a diagram with a bad crossing, in terms of its first bad crossing. -/
theorem descentValue_of_nonempty (a : Rˣ) (z δ : R) (Q : (Σ D : PD, D.Orientation) → R)
    (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) (h : (badSet X t).Nonempty) :
    descentValue a z δ Q X t =
      ((a ^ (-2 * X.1.sign X.2 ((badSet X t).min' h)) : Rˣ) : R) *
          descentValue a z δ Q (switched X ((badSet X t).min' h)) t +
        (X.1.sign X.2 ((badSet X t).min' h) : R) *
          ((a ^ (-X.1.sign X.2 ((badSet X t).min' h)) : Rˣ) : R) * z *
          Q (smoothed X ((badSet X t).min' h)) := by
  rw [descentValue, dif_pos h]

/-- A marking of the oriented diagram `X`, chosen once and for all. -/
noncomputable def chosenMarking (X : Σ D : PD, D.Orientation) : X.1.Dart → ℕ :=
  Classical.epsilon fun t => IsMarking X t

/-- The values of the oriented diagrams computed level by level: at level `0` every diagram gets
`δ ^ (c - 1)`, and at level `n + 1` a diagram is computed with its chosen marking, the smoothed
diagrams being evaluated at level `n`. -/
noncomputable def homflyLevel (a : Rˣ) (z δ : R) : ℕ → (Σ D : PD, D.Orientation) → R
  | 0, X => δ ^ (X.1.numComponentsB - 1)
  | n + 1, X => descentValue a z δ (homflyLevel a z δ n) X (chosenMarking X)

/-- The value of an oriented diagram: the diagram is computed, with its chosen marking, at the
level of its number of crossings. -/
noncomputable def homflyValue (a : Rˣ) (z δ : R) (X : Σ D : PD, D.Orientation) : R :=
  homflyLevel a z δ X.1.numCrossings X

end Descent

end LinkPoly
