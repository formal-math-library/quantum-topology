/-
The round circle with a curl, and the Kauffman multi-bracket.
-/
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.LinkPoly.CableIso

/-!
# The round circle with a curl

A code with a single crossing at which an arc joins a dart to the next dart counterclockwise is
determined, up to a relabelling, by the number of its components without crossings and by the
side, over or under, of that dart.  Hence the round circle with a curl added is a relabelling of
the code with one crossing `Diagram.Example.kinkCode`, and has its Kauffman multi-bracket.

* `Diagram.PD.edge_add_of_edge_eq_rot`: the arcs of a code with one crossing and a curl.
* `Diagram.PD.iso_of_edge_eq_rot`: two such codes differ by a relabelling.
* `Diagram.PD.AddsCurl.iso_kinkCode`: the round circle with a curl is a relabelling of the code
  with one crossing.
* `LinkPoly.multiBracket_eq_kink_of_addsCurl`: the multi-brackets agree.
-/

namespace Diagram

namespace PD

/-- **The arcs of a code with one crossing and a curl.**  If a code has a single crossing, and
an arc joins a dart `x` to the next dart counterclockwise, then a second arc joins the other
two darts: the `m`-th dart after `x` is joined to the next dart counterclockwise for `m = 0` and
`m = 2`, and to the next dart clockwise for `m = 1` and `m = 3`. -/
theorem edge_add_of_edge_eq_rot {X : PD} (x : X.Dart) (hx : X.edge x = X.rot x)
    (hc : ∀ c : X.Crossing, c = x.1) (m : ZMod 4) :
    X.edge (x.1, x.2 + m) = (x.1, x.2 + if m = 0 ∨ m = 2 then m + 1 else m - 1) := by
  obtain ⟨c, i⟩ := x
  have hfst : ∀ y : X.Dart, y = (c, y.2) := fun y => Prod.ext (hc y.1) rfl
  have e0 : X.edge (c, i) = (c, i + 1) := hx
  have e1 : X.edge (c, i + 1) = (c, i) := by rw [← e0, X.edge_edge]
  have e2 : X.edge (c, i + 2) = (c, i + 3) := by
    have h := hfst (X.edge (c, i + 2))
    have key : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → j = i + 3 := by decide
    have hne : ∀ i : ZMod 4, i + 2 ≠ i + 1 ∧ i + 2 ≠ i := by decide
    have h3 : (X.edge (c, i + 2)).2 = i + 3 := by
      refine key i _ (fun h' => ?_) (fun h' => ?_) (fun h' => ?_)
      · rw [h'] at h
        have h2 := congrArg X.edge h
        rw [X.edge_edge, e0] at h2
        exact (hne i).1 (congrArg Prod.snd h2)
      · rw [h'] at h
        have h2 := congrArg X.edge h
        rw [X.edge_edge, e1] at h2
        exact (hne i).2 (congrArg Prod.snd h2)
      · rw [h'] at h
        exact X.edge_ne _ h
    rw [h, h3]
  have e3 : X.edge (c, i + 3) = (c, i + 2) := by rw [← e2, X.edge_edge]
  have key : ∀ i m : ZMod 4,
      (i + m = i ∧ (i + if m = 0 ∨ m = 2 then m + 1 else m - 1) = i + 1) ∨
      (i + m = i + 1 ∧ (i + if m = 0 ∨ m = 2 then m + 1 else m - 1) = i) ∨
      (i + m = i + 2 ∧ (i + if m = 0 ∨ m = 2 then m + 1 else m - 1) = i + 3) ∨
      (i + m = i + 3 ∧ (i + if m = 0 ∨ m = 2 then m + 1 else m - 1) = i + 2) := by decide
  show X.edge (c, i + m) = (c, i + if m = 0 ∨ m = 2 then m + 1 else m - 1)
  rcases key i m with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-- **Codes with one crossing and a curl.**  Two codes with a single crossing each, in which an
arc joins a dart to the next dart counterclockwise, differ by a relabelling as soon as they have
as many components without crossings and the two darts both lie over or both lie under. -/
theorem iso_of_edge_eq_rot {D K : PD} (d : D.Dart) (k : K.Dart) (hd : D.edge d = D.rot d)
    (hk : K.edge k = K.rot k) (hcD : ∀ c : D.Crossing, c = d.1) (hcK : ∀ c : K.Crossing, c = k.1)
    (hl : D.loops = K.loops) (ho : D.isOver d = K.isOver k) : D.Iso K := by
  have hover : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → ∀ i m,
      f (i + m) = (decide (m = 1 ∨ m = 3) != f i) := by decide
  refine ⟨hl, ⟨fun _ => k.1, fun _ => d.1, fun c => (hcD c).symm, fun c => (hcK c).symm⟩,
    fun _ => k.2 - d.2, fun c j => ?_, fun c j => ?_⟩
  · obtain rfl : c = d.1 := hcD c
    obtain ⟨m, rfl⟩ : ∃ m, j = d.2 + m := ⟨j - d.2, by ring⟩
    have hj : d.2 + m + (k.2 - d.2) = k.2 + m := by ring
    show K.edge (k.1, d.2 + m + (k.2 - d.2)) = (k.1, (D.edge (d.1, d.2 + m)).2 + (k.2 - d.2))
    rw [hj, edge_add_of_edge_eq_rot d hd hcD m, edge_add_of_edge_eq_rot k hk hcK m]
    exact Prod.ext rfl (by ring)
  · obtain rfl : c = d.1 := hcD c
    obtain ⟨m, rfl⟩ : ∃ m, j = d.2 + m := ⟨j - d.2, by ring⟩
    have hj : d.2 + m + (k.2 - d.2) = k.2 + m := by ring
    have h1 : K.isOver (k.1, k.2 + m) = (decide (m = 1 ∨ m = 3) != K.isOver (k.1, k.2)) :=
      hover (fun j => K.isOver (k.1, j)) (K.isOver_rot k.1) k.2 m
    have h2 : D.isOver (d.1, d.2 + m) = (decide (m = 1 ∨ m = 3) != D.isOver (d.1, d.2)) :=
      hover (fun j => D.isOver (d.1, j)) (D.isOver_rot d.1) d.2 m
    have ho' : D.isOver (d.1, d.2) = K.isOver (k.1, k.2) := ho
    show K.isOver (k.1, d.2 + m + (k.2 - d.2)) = D.isOver (d.1, d.2 + m)
    rw [hj, h1, h2, ho']

/-- **The round circle with a curl.**  A diagram with one component and no crossing to which a
curl of sign `ε` is added is a relabelling of the code with one crossing in which the strand
through the darts `1` and `3` passes over exactly when `ε` is true. -/
theorem AddsCurl.iso_kinkCode {D D' : PD} {ε : Bool} (h : D.AddsCurl ε D')
    (h1 : D.numComponentsB = 1) (h0 : D.numCrossings = 0) : D'.Iso (Example.kinkCode ε) := by
  have h1' : D'.numComponentsB = 1 := by rw [← h.numComponents_eq, h1]
  obtain ⟨d, hd, ho, f, r, -, -, hmem, -, -⟩ := h
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  have hc : ∀ c : D'.Crossing, c = d.1 := fun c =>
    List.mem_singleton.1 ((hmem c).2 fun x => isEmptyElim x)
  have hpos : 0 < StateCircles.numCircles D'.edge D'.opp :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ d⟩, inferInstance⟩
  have hl : D'.loops = 0 := by
    have h2 := D'.numComponents_eq
    omega
  refine iso_of_edge_eq_rot (K := Example.kinkCode ε) d ((0 : Fin 1), 0) hd rfl hc
    (fun c => Subsingleton.elim (α := Fin 1) _ _) hl (ho.trans ?_)
  cases ε <;> rfl

end PD

end Diagram

namespace LinkPoly

open Diagram LaurentPolynomial Polynomial

/-- **The multi-bracket of the round circle with a curl.**  If `D'` is a diagram `D` with one
component and no crossing, with a curl of sign `ε` added, then for every polynomial the Kauffman
multi-bracket of `D'` is that of the code with one crossing in which the strand through the
darts `1` and `3` passes over exactly when `ε` is true. -/
theorem multiBracket_eq_kink_of_addsCurl {D D' : PD} {ε : Bool} (h : D.AddsCurl ε D')
    (h1 : D.numComponentsB = 1) (h0 : D.numCrossings = 0) (p : ℤ[T;T⁻¹][X]) :
    multiBracket D' (fun _ => p) = multiBracket (Example.kinkCode ε) (fun _ => p) :=
  multiBracketAt_eq_of_iso _ (h.iso_kinkCode h1 h0) (by rw [← h.numComponents_eq, h1]) p

end LinkPoly
