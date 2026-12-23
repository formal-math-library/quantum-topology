/-
Stackings of a link diagram and the arcs cut by a level.
-/
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.PlanarCrossings

/-!
# Stackings and the arcs cut by a level

A stacking of a link diagram (`LinkPoly.KauffmanDescent.IsStacking`) gives a height to every
passage of a strand through a crossing.  A level `t` *cuts* an arc when one end of the arc has
height less than `t` and the other end has height at least `t`.  The two conditions on a
stacking, one local minimum along every component and components in disjoint layers, say together
that every level cuts at most two arcs.  Counting the arcs cut by a level is the way in which
the other files show that heights obtained from a stacking are again a stacking.

## Main statements

* `Diagram.PD.IsPlanar.edge_ne_opp`: planar diagrams have no such arc.
-/

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram

namespace PD

/-- **No arc of a planar diagram joins the two sides of one passage.** -/
theorem IsPlanar.edge_ne_opp {D : PD} (hD : D.IsPlanar) (d : D.Dart) : D.edge d ≠ D.opp d := by
  classical
  intro hd
  obtain ⟨o⟩ := D.nonempty_orientation
  have hd' : D.edge (D.opp d) = d := by rw [← hd, D.edge_edge]
  have hA_edge : ∀ x, (D.edge x = d ∨ D.edge x = D.opp d) ↔ (x = d ∨ x = D.opp d) := by
    intro x
    constructor
    · rintro (h' | h')
      · right
        rw [← hd, ← h', D.edge_edge]
      · left
        rw [← hd', ← h', D.edge_edge]
    · rintro (h' | h')
      · right
        rw [h', hd]
      · left
        rw [h', hd']
  have hA_opp : ∀ x, (D.opp x = d ∨ D.opp x = D.opp d) ↔ (x = d ∨ x = D.opp d) := by
    intro x
    constructor
    · rintro (h' | h')
      · right
        rw [← h', D.opp_opp]
      · left
        have := congrArg D.opp h'
        rwa [D.opp_opp, D.opp_opp] at this
    · rintro (h' | h')
      · right
        rw [h']
      · left
        rw [h', D.opp_opp]
  have key := hD.sum_sign_comm o (fun x => x = d ∨ x = D.opp d)
    (fun x => ¬ (x = d ∨ x = D.opp d)) hA_edge hA_opp (fun x => not_congr (hA_edge x))
    (fun x => not_congr (hA_opp x))
  have hmem : ∀ (c : D.Crossing) (j : ZMod 4),
      (((c, j) : D.Dart) = d ∨ (c, j) = D.opp d) ↔ (c = d.1 ∧ (j = d.2 ∨ j = d.2 + 2)) := by
    intro c j
    obtain ⟨y, i⟩ := d
    simp only [PD.opp, Prod.mk.injEq]
    tauto
  have hex : ∀ i : ZMod 4, ((0 = i ∨ 0 = i + 2) ∧ ¬ (1 = i ∨ 1 = i + 2)) ∨
      (¬ (0 = i ∨ 0 = i + 2) ∧ (1 = i ∨ 1 = i + 2)) := by decide
  have hsign := D.sign_eq_one_or o d.1
  rw [Finset.sum_filter, Finset.sum_filter] at key
  have e1 := Finset.sum_eq_single (s := Finset.univ) (f := fun c : D.Crossing =>
      if (((c, if D.oddOver c then 1 else 0) : D.Dart) = d ∨
          (c, if D.oddOver c then 1 else 0) = D.opp d) ∧
        ¬ (((c, if D.oddOver c then 0 else 1) : D.Dart) = d ∨
          (c, if D.oddOver c then 0 else 1) = D.opp d) then D.sign o c else 0) d.1
    (fun c _ hc => if_neg fun hcon => hc ((hmem c _).1 hcon.1).1)
    (fun hcon => absurd (Finset.mem_univ _) hcon)
  have e2 := Finset.sum_eq_single (s := Finset.univ) (f := fun c : D.Crossing =>
      if ¬ (((c, if D.oddOver c then 1 else 0) : D.Dart) = d ∨
          (c, if D.oddOver c then 1 else 0) = D.opp d) ∧
        (((c, if D.oddOver c then 0 else 1) : D.Dart) = d ∨
          (c, if D.oddOver c then 0 else 1) = D.opp d) then D.sign o c else 0) d.1
    (fun c _ hc => if_neg fun hcon => hc ((hmem c _).1 hcon.2).1)
    (fun hcon => absurd (Finset.mem_univ _) hcon)
  rw [e1, e2] at key
  simp only [hmem, true_and] at key
  rcases hex d.2 with h' | h' <;> cases hov : D.oddOver d.1 <;>
    simp only [hov, if_true, if_false, Bool.false_eq_true, h'.1, h'.2, not_true_eq_false,
      not_false_eq_true, and_self] at key <;> omega

end PD

end FurtherProofs.RationalSurgery.Diagram
