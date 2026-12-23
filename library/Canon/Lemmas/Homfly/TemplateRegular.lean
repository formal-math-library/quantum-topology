/-
The system of arcs of an oriented link diagram has the incidences that the skein-template walk
needs, and switching a crossing of the diagram switches it in the system.
-/
import Canon.Lemmas.Homfly.TemplateNet
import Canon.Lemmas.LinkPoly.DescentSkein

/-!
# The arcs of an oriented diagram form a regular system

* `LinkPoly.Template.turnDart_eq_opp`: a strand that arrives at a spliced crossing leaves it at
  the dart opposite to the one at which the other strand arrives.
* `LinkPoly.Template.netOf_isRegular`: the system of arcs of an oriented diagram is regular.
* `LinkPoly.Template.netOf_switched`: the system of arcs of a diagram with a crossing switched is
  the system of the diagram with that crossing switched.
-/

namespace LinkPoly

namespace Template

open Diagram

/-- The dart at which a strand leaves a spliced crossing lies at that crossing. -/
theorem turnDart_fst {D : PD} (o : D.Orientation) (e : D.Dart) : (turnDart o e).1 = e.1 := by
  unfold turnDart
  split_ifs <;> rfl

/-- A strand that arrives at a spliced crossing at the dart `e` leaves it opposite to the dart
`e'` at which the other strand arrives. -/
theorem turnDart_eq_opp {D : PD} (o : D.Orientation) {e e' : D.Dart} (hc : e'.1 = e.1)
    (hne : e ≠ e') (he : o.out e = false) (he' : o.out e' = false) :
    turnDart o e = D.opp e' := by
  obtain ⟨c, i⟩ := e
  obtain ⟨c', j⟩ := e'
  obtain rfl : c' = c := hc
  have key : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 2) = !f k) → ∀ i j : ZMod 4, j ≠ i →
      f i = false → f j = false → (if f (i + 1) = true then i + 1 else i - 1) = j + 2 := by
    decide
  have h := key (fun k => o.out (c', k)) (fun k => o.out_opp (c', k)) i j
    (fun h => hne (by rw [h])) he he'
  unfold turnDart PD.opp
  simp only at h ⊢
  split_ifs with h1
  · rw [if_pos h1] at h
    rw [h]
  · rw [if_neg h1] at h
    rw [h]

/-- A strand arrives at the end of an arc. -/
theorem out_edge_arc {D : PD} (o : D.Orientation) (d : Arc D o) : o.out (D.edge d.1) = false := by
  rw [o.out_edge, d.2]
  rfl

/-- The system of arcs of an oriented diagram is regular: the arc at the dart `d` starts at the
crossing of `d`. -/
theorem netOf_isRegular (D : PD) (o : D.Orientation) :
    (netOf D o).IsRegular (fun d => d.1.1) where
  str_injective := by
    intro d d' h
    have h1 : D.opp (D.edge d.1) = D.opp (D.edge d'.1) := congrArg Subtype.val h
    have h2 : D.edge d.1 = D.edge d'.1 := by
      have := congrArg D.opp h1
      rwa [D.opp_opp, D.opp_opp] at this
    have h3 := congrArg D.edge h2
    rw [D.edge_edge, D.edge_edge] at h3
    exact Subtype.ext h3
  turn_injective := by
    intro d d' h
    have h1 : turnDart o (D.edge d.1) = turnDart o (D.edge d'.1) := congrArg Subtype.val h
    have hc : (D.edge d'.1).1 = (D.edge d.1).1 := by
      rw [← turnDart_fst o (D.edge d'.1), ← turnDart_fst o (D.edge d.1), h1]
    by_cases hne : D.edge d.1 = D.edge d'.1
    · have h3 := congrArg D.edge hne
      rw [D.edge_edge, D.edge_edge] at h3
      exact Subtype.ext h3
    · exfalso
      have e1 := turnDart_eq_opp o hc hne (out_edge_arc o d) (out_edge_arc o d')
      have e2 := turnDart_eq_opp o hc.symm (fun h => hne h.symm) (out_edge_arc o d')
        (out_edge_arc o d)
      rw [e1, e2] at h1
      have := congrArg D.opp h1
      rw [D.opp_opp, D.opp_opp] at this
      exact hne this.symm
  src_str := fun _ => rfl
  src_turn := fun d => turnDart_fst o (D.edge d.1)
  eq_or_of_hit_eq := by
    intro d d' h
    have hc : (D.edge d'.1).1 = (D.edge d.1).1 := h.symm
    by_cases hne : D.edge d.1 = D.edge d'.1
    · left
      have h3 := congrArg D.edge hne
      rw [D.edge_edge, D.edge_edge] at h3
      exact Subtype.ext h3
    · right
      have e1 := turnDart_eq_opp o hc hne (out_edge_arc o d) (out_edge_arc o d')
      have e2 := turnDart_eq_opp o hc.symm (fun h => hne h.symm) (out_edge_arc o d')
        (out_edge_arc o d)
      exact ⟨Subtype.ext e1, Subtype.ext e2.symm⟩

/-- The system of arcs of the diagram with the crossing `x` switched is the system of arcs of the
diagram with `x` switched. -/
theorem netOf_switched (X : Σ D : PD, D.Orientation) (x : X.1.Crossing) :
    netOf (Descent.switched X x).1 (Descent.switched X x).2 = (netOf X.1 X.2).switch x := by
  have hs : (Descent.switched X x).1.sign (Descent.switched X x).2 =
      fun k => if k = x then -X.1.sign X.2 k else X.1.sign X.2 k := by
    funext k
    by_cases hk : k = x
    · rw [hk, if_pos rfl]
      exact Descent.sign_switched_self X x
    · rw [if_neg hk]
      exact Descent.sign_switched_of_ne X hk
  unfold netOf Net.switch
  simp only [hs]
  rfl

end Template

end LinkPoly
