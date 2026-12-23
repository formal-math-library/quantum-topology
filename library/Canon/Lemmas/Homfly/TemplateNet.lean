/-
The system of arcs of an oriented link diagram, for the skein-template walk.
-/
import Canon.Lemmas.Homfly.TemplateWalk
import Canon.Diagram.Code

/-!
# The arcs of an oriented link diagram

The skein-template walk of `Canon/Lemmas/Homfly/TemplateWalk.lean` runs on the arcs of an oriented
diagram: an arc is named by the dart at which it leaves a crossing.

## Main definitions

* `LinkPoly.Template.netOf`: the system of arcs of an oriented diagram.
* `LinkPoly.Template.leaves`: the leaves of the decision tree of the skein-template algorithm for
  a numbering of the arcs.

## Main statements

* `LinkPoly.Template.card_arc_le`: a diagram with `n` crossings has at most `2 * n` arcs.
* `LinkPoly.Template.startWith_arcList`, `LinkPoly.Template.contWith_arcList`: a walk that keeps
  its records in terms of darts starts again, goes on and closes components as the walk on the
  arcs does.
-/

namespace LinkPoly

namespace Template

open Diagram

/-- The dart at which a strand that arrives at the dart `e` leaves its crossing when the crossing
is spliced: the dart next to `e` at which a strand leaves. -/
def turnDart {D : PD} (o : D.Orientation) (e : D.Dart) : D.Dart :=
  if o.out (e.1, e.2 + 1) then (e.1, e.2 + 1) else (e.1, e.2 - 1)

/-- A strand leaves a spliced crossing at the dart `turnDart o e`. -/
theorem out_turnDart {D : PD} (o : D.Orientation) (e : D.Dart) : o.out (turnDart o e) = true := by
  unfold turnDart
  split_ifs with h
  · exact h
  · have h2 := o.out_opp (e.1, e.2 + 1)
    have e3 : D.opp (e.1, e.2 + 1) = (e.1, e.2 - 1) := by
      unfold PD.opp
      congr 1
      ring_nf
      have : ∀ i : ZMod 4, 3 + i = -1 + i := by decide
      exact this _
    rw [e3] at h2
    rw [h2]
    simpa using h

/-- A strand that arrives at a crossing leaves it at the opposite dart. -/
theorem out_opp_edge {D : PD} (o : D.Orientation) {d : D.Dart} (h : o.out d = true) :
    o.out (D.opp (D.edge d)) = true := by
  rw [o.out_opp, o.out_edge, h]
  rfl

/-- The arcs of an oriented diagram, named by the darts at which they leave a crossing. -/
abbrev Arc (D : PD) (o : D.Orientation) : Type := {d : D.Dart // o.out d = true}

/-- The system of arcs of an oriented diagram: the arc that leaves a crossing at the dart `d` ends
at the crossing of the dart `D.edge d`; it is continued straight by the arc at the opposite dart
and, along the splice of that crossing, by the arc at the neighbouring dart. -/
def netOf (D : PD) (o : D.Orientation) : Net (Arc D o) D.Crossing where
  hit d := (D.edge d.1).1
  str d := ⟨D.opp (D.edge d.1), out_opp_edge o d.2⟩
  turn d := ⟨turnDart o (D.edge d.1), out_turnDart o _⟩
  isOver d := D.isOver (D.edge d.1)
  sign := D.sign o

/-- The arcs among the darts of a list, in the order of the list. -/
def arcList (D : PD) (o : D.Orientation) (L : List D.Dart) : List (Arc D o) :=
  L.filterMap fun d => if h : o.out d = true then some ⟨d, h⟩ else none

/-- The leaves of the decision tree of the skein-template algorithm for the oriented diagram `D`
whose arcs are numbered with the help of the list `ord`: the arcs at the darts of `ord` come
first, then the others in the order of the darts. -/
def leaves (D : PD) (o : D.Orientation) (ord : List D.Dart) : List (ℕ × ℕ × ℤ × ℕ) :=
  Start (netOf D o) (arcList D o (ord ++ D.dartList)) [] [] [] (0, 0, 0, D.loops)

/-- An oriented diagram with `n` crossings has at most `2 * n` arcs. -/
theorem card_arc_le (D : PD) (o : D.Orientation) :
    Fintype.card (Arc D o) ≤ D.numCrossings + D.numCrossings := by
  show Fintype.card {d : D.Dart // o.out d = true} ≤ _
  have h1 : Fintype.card {d : D.Dart // o.out d = true} ≤
      Fintype.card {d : D.Dart // ¬ o.out d = true} :=
    Fintype.card_le_of_injective
      (fun d => ⟨D.opp d.1, by rw [o.out_opp, d.2]; simp⟩)
      (fun d d' h => Subtype.ext (D.oppPerm.injective (congrArg Subtype.val h)))
  have h2 := Fintype.card_subtype_compl (fun d : D.Dart => o.out d = true)
  have h3 : Fintype.card D.Dart = 4 * D.numCrossings := by
    simp [ZMod.card, Nat.mul_comm]
  have h4 := Fintype.card_subtype_le (fun d : D.Dart => o.out d = true)
  omega

/-- The first arc of a list of darts that has not been walked, found among the darts: the walk on
the arcs starts again where a walk on the darts does. -/
theorem startWith_arcList (D : PD) (o : D.Orientation) (L : List D.Dart) (tr : List (Arc D o))
    (W : List (Arc D o) → Arc D o → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ))
    (V : D.Dart → List (ℕ × ℕ × ℤ × ℕ)) (l : ℕ × ℕ × ℤ × ℕ)
    (h : ∀ a : Arc D o, a ∉ tr → V a.1 = W tr a l) :
    (match L.find? fun d => o.out d && !decide (d ∈ tr.map Subtype.val) with
      | some d => V d
      | none => [l]) = startWith (arcList D o L) W tr l := by
  unfold startWith
  induction L with
  | nil => rfl
  | cons d L ih =>
    unfold arcList at ih ⊢
    rw [List.find?_cons, List.filterMap_cons]
    by_cases hd : o.out d = true
    · have hm : d ∈ tr.map Subtype.val ↔ (⟨d, hd⟩ : Arc D o) ∈ tr := by
        simp [hd]
      rw [dif_pos hd]
      simp only [List.find?_cons]
      by_cases hd' : (⟨d, hd⟩ : Arc D o) ∈ tr
      · simp only [hd, hm.mpr hd', hd', Bool.true_and, decide_true, Bool.not_true, not_true,
          decide_false]
        exact ih
      · simp only [hd, hm, hd', Bool.true_and, decide_false, Bool.not_false, not_false_eq_true,
          decide_true]
        exact h ⟨d, hd⟩ hd'
    · rw [dif_neg hd]
      simp only [Bool.not_eq_true] at hd
      simp only [hd, Bool.false_and]
      exact ih

/-- The walk on the arcs goes on, or closes a component, where a walk on the darts does. -/
theorem contWith_arcList (D : PD) (o : D.Orientation) (L : List D.Dart) (tr : List (Arc D o))
    (W : List (Arc D o) → Arc D o → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ))
    (V : D.Dart → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)) (d' : Arc D o) (l : ℕ × ℕ × ℤ × ℕ)
    (h : ∀ (a : Arc D o) (l' : ℕ × ℕ × ℤ × ℕ), a ∉ tr → V a.1 l' = W tr a l') :
    (if d'.1 ∈ tr.map Subtype.val then
      match L.find? fun d => o.out d && !decide (d ∈ tr.map Subtype.val) with
      | some d => V d (l.1, l.2.1, l.2.2.1, l.2.2.2 + 1)
      | none => [(l.1, l.2.1, l.2.2.1, l.2.2.2 + 1)]
    else V d'.1 l) = contWith (arcList D o L) W tr d' l := by
  have hm : d'.1 ∈ tr.map Subtype.val ↔ d' ∈ tr := by
    simp
  unfold contWith
  by_cases hd : d' ∈ tr
  · rw [if_pos (hm.mpr hd), if_pos hd]
    exact startWith_arcList D o L tr W _ _ fun a ha => h a _ ha
  · rw [if_neg (fun h' => hd (hm.mp h')), if_neg hd]
    exact h d' l hd

end Template

end LinkPoly
