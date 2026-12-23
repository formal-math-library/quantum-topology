import Canon.Bridge.Proofs.Knot.LongKnot.Isotopy
import Canon.GaussDiagram.Formula.LongKnot

/-!
# Isotopy of long knots

In the proofs a long knot is a curve that is the first axis outside a window, with a radius, and
`Canon.Tie.IsLongIsotopic` joins two of them by a smooth family with one radius.  This is the
official isotopy `Knot.LongKnot.Isotopic`.

## Main results

* `isotopic_iff_isLongIsotopic`: the relations agree on long knots.
* `isLongIsotopic_iff`: only long knots are related.
-/

open Function Set
open scoped ContDiff

namespace Published3.Links.LongKnotIsotopy

/-- Both parametrise the first axis in the same way. -/
theorem line_eq_axis : Knot.LongKnot.line = Canon.Tie.axis := by
  funext t
  ext i
  fin_cases i <;> simp [Knot.LongKnot.line, Canon.Tie.axis]

/-- Two long knots are isotopic exactly when their curves are so in the sense of the proofs. -/
theorem isotopic_iff_isLongIsotopic (K K' : Knot.LongKnot) :
    K.Isotopic K' ↔ Canon.Tie.IsLongIsotopic K K' := by
  constructor
  · rintro ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩
    exact .of_family (L := fun u => F u) hF (R₀ := R)
      (fun u t ht => by rw [hR u t ht, line_eq_axis]) (fun u _ => (F u).deriv_ne_zero')
      fun u _ => (F u).injective'
  · rintro ⟨R, L, hL, hlong, h0, h1⟩
    refine ⟨fun u => ⟨L u, (hlong u).smooth, (hlong u).deriv_ne_zero, (hlong u).injective, R,
      fun t ht => by rw [(hlong u).eq_axis t ht, line_eq_axis]⟩, hL,
      ⟨R, fun u t ht => ((hlong u).eq_axis t ht).trans (congrFun line_eq_axis t).symm⟩,
      Knot.LongKnot.ext (congrFun h0), Knot.LongKnot.ext (congrFun h1)⟩

/-- The curves that the proofs call isotopic are those of isotopic long knots. -/
theorem isLongIsotopic_iff {l l' : ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.Tie.IsLongIsotopic l l' ↔
      ∃ K K' : Knot.LongKnot, K.toFun = l ∧ K'.toFun = l' ∧ K.Isotopic K' := by
  constructor
  · intro h
    obtain ⟨R, h0, h1⟩ := h.exists_isLongKnot
    let K : Knot.LongKnot := ⟨l, h0.smooth, h0.deriv_ne_zero, h0.injective, R,
      fun t ht => by rw [h0.eq_axis t ht, line_eq_axis]⟩
    let K' : Knot.LongKnot := ⟨l', h1.smooth, h1.deriv_ne_zero, h1.injective, R,
      fun t ht => by rw [h1.eq_axis t ht, line_eq_axis]⟩
    exact ⟨K, K', rfl, rfl, (isotopic_iff_isLongIsotopic K K').2 h⟩
  · rintro ⟨K, K', rfl, rfl, h⟩
    exact (isotopic_iff_isLongIsotopic K K').1 h

end Published3.Links.LongKnotIsotopy
