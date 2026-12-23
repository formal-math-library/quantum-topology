/-
Closures of rational tangles without free circles.
-/
import Canon.Bridge.Proofs.Knot.TwoBridgeType
import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Lemmas.Diagram.RationalLoops

/-!
# Closures of rational tangles without free circles

The denominator closure of a rational tangle has no free circle if the value of the tangle has a
numerator and a denominator different from zero.

## Main results

* `Published2.Links.TwoBridge.numFreeCircles_eq_zero_or`
-/

open Canon (continuedFractionPair)
open Canon.UnorientedVirtualTangleDiagram (rationalTangle denominatorClosure)

namespace Published2.Links.TwoBridge

/-- The value of a continued fraction is the same pair in the two parts of the library. -/
theorem fraction_eq_continuedFractionPair :
    ∀ l : List ℤ, Diagram.fraction l = continuedFractionPair l
  | [] => rfl
  | a :: l => by
    simp only [Diagram.fraction, continuedFractionPair, fraction_eq_continuedFractionPair l]

section Arcs

open Diagram Canon Sum

/-- If the end `NE` of a rational tangle diagram is not joined to a crossing then the outermost band
is empty. -/
theorem eq_zero_of_edge_rationalAux : ∀ {b : Bool} {a : ℤ} {l : List ℤ} {y : Fin 2 ⊕ Fin 2},
    (rationalAux b (a :: l)).edge (inr endNE) = inr y → a = 0
  | true, a, l, y, h => by
    by_contra ha
    exact ((edge_iterate_inr (g := hTwist (decide (0 < a))) (S := [endNE, endSE])
      (fun h => edge_addCrossing_inr (by decide) (by decide) (by decide) h) h).1
        (Int.natAbs_ne_zero.2 ha)).1 (by simp)
  | false, a, l, y, h => by
    by_contra ha
    exact ((edge_iterate_inr (g := vTwist (decide (0 < a))) (S := [endNW, endNE])
      (fun h => edge_addCrossing_inr (by decide) (by decide) (by decide) h) h).1
        (Int.natAbs_ne_zero.2 ha)).1 (by simp)

/-- If the end `NE` of a rational tangle diagram is not joined to a crossing then it has no
crossings, and is one of the two diagrams without crossings. -/
theorem rationalAux_eq_of_edge : ∀ {b : Bool} {l : List ℤ} {y : Fin 2 ⊕ Fin 2},
    (rationalAux b l).edge (inr endNE) = inr y →
      rationalAux b l = inftyTangle ∨ rationalAux b l = zeroTangle
  | true, [], _, _ => Or.inl rfl
  | false, [], _, _ => Or.inr rfl
  | true, a :: l, _, h => by
    obtain rfl := eq_zero_of_edge_rationalAux h
    exact rationalAux_eq_of_edge (b := false) h
  | false, a :: l, _, h => by
    obtain rfl := eq_zero_of_edge_rationalAux h
    exact rationalAux_eq_of_edge (b := true) h

/-- A rational tangle whose value has a denominator different from zero has a denominator closure
without free circles or is the tangle of two horizontal arcs, of value zero. -/
theorem numFreeCircles_eq_zero_or {l : List ℤ} (h2 : (continuedFractionPair l).2 ≠ 0) :
    (denominatorClosure (UnorientedVirtualTangleDiagram.rationalTangle l)).numFreeCircles = 0 ∨
      Diagram.rationalTangle l = zeroTangle ∧ (continuedFractionPair l).1 = 0 := by
  rw [← fraction_eq_continuedFractionPair] at h2 ⊢
  obtain ⟨hl, harc⟩ := rationalAux_arcs true l
  have hW : (Diagram.rationalTangle l).edge (inr endNW) ≠ inr endSW := fun h => by
    rcases harc _ _ h with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact h2 h
  rcases h : (Diagram.rationalTangle l).edge (inr endNE) with c | y
  · refine Or.inl ((Diagram.isIso_denominatorClosure_rationalTangle l).1.trans ?_)
    have hd : detach (Diagram.rationalTangle l).edge (inr endNW) (inr endSW) (inr endNE) = inl c :=
      (detach_apply_of_ne_of_ne (Diagram.rationalTangle l).edge_edge (by simp) (by simp)
        (by simp [h]) (by simp [h])).trans h
    change (Diagram.rationalTangle l).loops + (if _ then 1 else 0) + (if _ then 1 else 0) = 0
    rw [show (Diagram.rationalTangle l).loops = 0 from hl, if_neg hW, hd, if_neg Sum.inl_ne_inr]
  · refine Or.inr ⟨(rationalAux_eq_of_edge h).resolve_left fun h => hW ?_,
      (harc _ _ h).elim And.right fun h => absurd h.2 h2⟩
    rw [Diagram.rationalTangle, h]
    decide

end Arcs

end Published2.Links.TwoBridge
