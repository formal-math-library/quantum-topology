/-
The sum of the signs of the self-crossings of a link diagram under the erasure of crossings.
-/
import Canon.Lemmas.LinkPoly.KauffmanStacking
import Canon.Lemmas.Diagram.MoveSigns

/-!
# Self-crossing signs and the erasure of a curl or a two-sided face

The construction of Kauffman's invariant of regular isotopy in
`Canon.Lemmas.LinkPoly.KauffmanDescent` gives a standard diagram the value
`a ^ selfWrithe D * d ^ (components - 1)`, where `selfWrithe D` is the sum of the signs of the
crossings at which a component meets itself.  This file computes how that sum changes when
crossings are erased, the strands being pulled straight through them: the crossings that are kept
keep their signs and keep being self-crossings or not, so the sum changes by the signs of the
erased self-crossings.  A curl is a self-crossing, so erasing it changes the sum by its sign; the
two crossings of a two-sided face lie on the same strands and have opposite signs, so erasing
them changes nothing.

## Main statements

* `LinkPoly.KauffmanDescent.selfWrithe_of_erasesVia`: the general count.
* `LinkPoly.KauffmanDescent.selfWrithe_of_erases_curl`: erasing a curl.
* `LinkPoly.KauffmanDescent.selfWrithe_of_erases_bigon`: erasing a two-sided face.
-/

namespace Diagram

namespace PD

/-- Whether the two strands through a crossing lie on one component is read off at any dart of
the crossing and the next dart around it. -/
theorem componentOf_rot_eq_iff (D : PD) (d : D.Dart) :
    D.componentOf (D.rot d) = D.componentOf d ↔
      D.componentOf (d.1, 0) = D.componentOf (d.1, 1) := by
  obtain ⟨c, i⟩ := d
  have h02 : D.componentOf (c, 2) = D.componentOf (c, 0) := D.componentOf_opp (c, 0)
  have h13 : D.componentOf (c, 3) = D.componentOf (c, 1) := D.componentOf_opp (c, 1)
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · exact eq_comm
  · show D.componentOf (c, 2) = D.componentOf (c, 1) ↔ _
    rw [h02]
  · show D.componentOf (c, 3) = D.componentOf (c, 2) ↔ _
    rw [h13, h02]
    exact eq_comm
  · show D.componentOf (c, 0) = D.componentOf (c, 3) ↔ _
    rw [h13]

end PD

end Diagram

namespace LinkPoly

namespace KauffmanDescent

open Diagram PD

/-- The sum of the signs of the self-crossings of a diagram is that of the diagram with the
crossings of a list erased plus the signs of the erased self-crossings, for any orientation of
the diagram. -/
theorem selfWrithe_of_erasesVia {D₀ D : PD} {cs : List D.Crossing} {f : D₀.Crossing → D.Crossing}
    {r : D₀.Crossing → ZMod 4} (hcs : cs.Nodup) (he : D.ErasesVia cs D₀ f r)
    (o : D.Orientation) :
    selfWrithe D = selfWrithe D₀ +
      ∑ c ∈ cs.toFinset, if D.componentOf (c, 0) = D.componentOf (c, 1) then D.sign o c else 0 := by
  obtain ⟨o₀, ho₀⟩ := he.exists_orientation o
  rw [selfWrithe_eq D o, selfWrithe_eq D₀ o₀, he.sum_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : D.sign o (f x) = D₀.sign o₀ x :=
    sign_eq_of_dart_eq o₀ o x (f x) (r x) (fun i => he.2.2.2.2 x i) fun i => ho₀ x i
  have hc : D.componentOf (f x, 0) = D.componentOf (f x, 1) ↔
      D₀.componentOf (x, 0) = D₀.componentOf (x, 1) := by
    have hrot : D.rot (relabelDart f r (x, 0)) = relabelDart f r (x, 1) :=
      rot_relabelDart f r (x, 0)
    rw [← componentOf_relabelDart_eq_iff hcs he (x, 0) (x, 1), ← hrot]
    exact (componentOf_rot_eq_iff D (relabelDart f r (x, 0))).symm.trans eq_comm
  rw [hs, if_congr hc rfl rfl]

/-- Erasing a curl changes the sum of the signs of the self-crossings by the sign of the
crossing of the curl, which is `-1` if the dart of the curl lies on the over strand and `1`
otherwise. -/
theorem selfWrithe_of_erases_curl {D₀ D : PD} {dd : D.Dart} (hd : D.edge dd = D.rot dd)
    (he : D.Erases [dd.1] D₀) :
    selfWrithe D = selfWrithe D₀ + (if D.isOver dd then -1 else 1) := by
  obtain ⟨f, r, he⟩ := he
  obtain ⟨o⟩ := D.nonempty_orientation
  have hself : D.componentOf (dd.1, 0) = D.componentOf (dd.1, 1) := by
    rw [← componentOf_rot_eq_iff D dd, ← hd]
    exact D.componentOf_edge dd
  rw [selfWrithe_of_erasesVia (List.nodup_singleton _) he o, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.sum_singleton, if_pos hself,
    D.sign_of_edge_eq_rot o dd hd]

/-- Erasing the two crossings of a face with two sides, one strand passing over the other, does
not change the sum of the signs of the self-crossings. -/
theorem selfWrithe_of_erases_bigon {D₀ D : PD} {p q : D.Dart} (hpq : p.1 ≠ q.1)
    (h₁ : D.edge (D.rot p) = q) (h₂ : D.edge (D.rot q) = p) (hov : D.isOver p ≠ D.isOver q)
    (he : D.Erases [p.1, q.1] D₀) : selfWrithe D = selfWrithe D₀ := by
  obtain ⟨f, r, he⟩ := he
  obtain ⟨o⟩ := D.nonempty_orientation
  have hself : D.componentOf (p.1, 0) = D.componentOf (p.1, 1) ↔
      D.componentOf (q.1, 0) = D.componentOf (q.1, 1) := by
    have e₁ : D.componentOf q = D.componentOf (D.rot p) := by
      rw [← h₁]
      exact D.componentOf_edge _
    have e₂ : D.componentOf p = D.componentOf (D.rot q) := by
      rw [← h₂]
      exact D.componentOf_edge _
    rw [← componentOf_rot_eq_iff D p, ← componentOf_rot_eq_iff D q, e₁, e₂]
    exact eq_comm
  have hs := D.sign_add_sign_of_bigon o p q h₁ h₂ hov
  rw [selfWrithe_of_erasesVia (List.nodup_cons.2
    ⟨fun hm => hpq (List.mem_singleton.1 hm), List.nodup_singleton _⟩) he o,
    List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.sum_pair hpq, if_congr hself rfl rfl]
  split_ifs
  · rw [hs, add_zero]
  · rw [add_zero, add_zero]

end KauffmanDescent

end LinkPoly
