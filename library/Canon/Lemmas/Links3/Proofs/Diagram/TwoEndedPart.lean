import Canon.Lemmas.ColoredJones.Tail.PartGluing
import Canon.Lemmas.Perm.DeletePoint
import Canon.Published3.LinkDiagram.TwoPointCurve

/-!
# Parts of a link diagram with two ends

The parts of a link diagram that are joined to the rest at two darts are the parts on one side of a
closed curve that meets the diagram in two points.

## Main results

* `Published3.Links.TwoEndedPart.isTwoEnded_iff`: the two notions are the same.
-/

namespace Published3.Links.TwoEndedPart

open Diagram Finset

variable {D : PD} {S : Finset D.Crossing} {u v : D.Dart}

/-- The arcs that lead out of a part of a diagram are not just one: its crossings have an even
number of darts, and the arcs inside it join them in pairs. -/
theorem not_forall_edge_notMem_iff_eq (hu : u.1 ∈ S) :
    ¬ ∀ d : D.Dart, d.1 ∈ S → ((D.edge d).1 ∉ S ↔ d = u) := fun h => by
  have hodd : Odd ((S ×ˢ (univ : Finset (ZMod 4))).erase u).card := by
    rw [card_erase_of_mem (mem_product.2 ⟨hu, mem_univ _⟩), card_product, card_univ, ZMod.card]
    have : 0 < S.card := card_pos.2 ⟨_, hu⟩
    exact ⟨2 * S.card - 1, by omega⟩
  refine Nat.not_even_iff_odd.2 hodd (Equiv.Perm.even_card_of_involutive (f := D.edge)
    (fun d _ => D.edge_edge d) (fun d _ => D.edge_ne d) fun d hd => ?_)
  rw [mem_erase, mem_product] at hd ⊢
  refine ⟨fun he => (h u hu).2 rfl ?_, not_not.1 (mt (h d hd.2.1).1 hd.1), mem_univ _⟩
  rw [← he, D.edge_edge]
  exact hd.2.1

/-- **A part with two ends is one side of a curve that meets the diagram in two points.**  The
crossings `S` are joined to the rest of the diagram `D` at most at the different darts `u` and `v`
exactly when they are the crossings on one side of a closed curve that meets `D` in two points, with
these darts at the two ends. -/
theorem isTwoEnded_iff : D.IsTwoEnded S u v ↔ LinkDiagram.IsTwoEndedPart D S u v := by
  constructor
  · intro h
    refine ⟨⟨h.mem_left, h.mem_right⟩, ?_⟩
    by_cases hu : (D.edge u).1 ∈ S
    · have huv := h.edge_left hu
      refine Or.inr ⟨huv, fun d hd => ?_⟩
      by_cases hdu : d = u
      · rwa [hdu]
      by_cases hdv : d = v
      · rw [hdv, ← huv, D.edge_edge]
        exact h.mem_left
      exact (h.closed d hd hdu hdv).1
    · refine Or.inl fun d hd => ⟨fun hd' => ?_, ?_⟩
      · by_contra hne
        rw [not_or] at hne
        exact hd' (h.closed d hd hne.1 hne.2).1
      · rintro (rfl | rfl)
        · exact hu
        · exact fun hv => hu (by rw [← h.edge_right hv, D.edge_edge]; exact h.mem_right)
  · rintro ⟨⟨hu, hv⟩, h | ⟨huv, h⟩⟩
    · refine ⟨hu, hv, ?_, fun y hy hyu hyv => ?_⟩
      · rintro rfl
        exact not_forall_edge_notMem_iff_eq hu (by simpa using h)
      · have hy' : (D.edge y).1 ∈ S := not_not.1 (mt (h y hy).1 (not_or.2 ⟨hyu, hyv⟩))
        refine ⟨hy', fun he => ?_, fun he => ?_⟩
        · exact (h u hu).2 (Or.inl rfl) (by rw [← he, D.edge_edge]; exact hy)
        · exact (h v hv).2 (Or.inr rfl) (by rw [← he, D.edge_edge]; exact hy)
    · refine ⟨hu, hv, fun he => D.edge_ne u (huv.trans he.symm), fun y hy hyu hyv =>
        ⟨h y hy, fun he => hyv ?_, fun he => hyu ?_⟩⟩
      · rw [← huv, ← he, D.edge_edge]
      · rw [← D.edge_edge u, huv, ← he, D.edge_edge]

end Published3.Links.TwoEndedPart
