import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.Homology.CochainReading
import Canon.Models.FurtherTheory.ColouredLink.LinkComplex

/-!
# Coloured links as coloured tangles without ends

An object of the category of coloured tangles without ends is a link diagram.  Its complex there,
with a projector on every arc, is homotopy equivalent to the complex of the coloured link diagram,
with one projector on every component, moved by the global shifts.

## Main results

* `Diagram.PD.nonempty_homotopyEquiv_colouredComplex_tangle`
-/

open BarNatan CategoryTheory FurtherTheory.ColouredLink OrientedTangleDiagram

namespace Diagram.PD

/-- **The complex of a coloured link is its complex as a tangle.**  An object of the category of
coloured tangles without ends is an oriented link diagram `T`.  With one projector on every
component, the global shifts by its numbers of positive and negative crossings, and negated degrees,
the complex of the coloured diagram is homotopy equivalent to the complex of `T` in that
category. -/
theorem nonempty_homotopyEquiv_colouredComplex_tangle (R : Type) [CommRing R] {m : ℕ} (hm : 0 < m)
    (T : ColouredTangleCategory [] R m) {k : ℕ} (e : (toPD T).Component ≃ Fin k)
    (cut : (toPD T).CutPoints (toOrientation T)) {pos neg : ℤ}
    (hpos : pos = cableNumPositive (toPD T) (toOrientation T) (colourMult e fun _ => m))
    (hneg : neg = cableNumNegative (toPD T) (toOrientation T) (colourMult e fun _ => m)) :
    Nonempty (HomotopyEquiv ((ChainComplex.cochainComplexEquivalence _).functor.obj
        (shiftedComplex (ShiftedDotted.shiftBy R 0 (pos - 2 * neg)) neg (Or.inr rfl)
          (colouredComplex R e (fun _ => m) (fun _ => hm) cut (Or.inr rfl))))
      (Nat.zero_mul m ▸ ColouredTangleCategory.forget.obj T :
        CochainComplex (Mat_ (ShiftedDotted R 0)) ℤ)) := by
  obtain ⟨f⟩ := nonempty_homotopyEquiv_projectorComplex R T hm e cut (Or.inr rfl)
  have hnext (a : ℤ) : (ComplexShape.down ℤ).next 0 * -a = a := by
    rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel 0 (-1) from rfl)]
    ring
  have hL : shiftedLinkComplex R e hm cut (Or.inr rfl) =
      shiftedComplex (ShiftedDotted.shiftBy R 0 (pos - 2 * neg)) neg (Or.inr rfl)
        (colouredComplex R e (fun _ => m) (fun _ => hm) cut (Or.inr rfl)) := by
    subst hpos hneg
    exact congrArg (shiftedComplex (ShiftedDotted.shiftBy R 0 _) · (Or.inr rfl) _) (hnext _)
  rw [hL] at f
  have hcast (k k' : ℕ) (h : k = k') (K : ChainComplex (Mat_ (ShiftedDotted R k)) ℤ) :
      (h ▸ (ChainComplex.cochainComplexEquivalence _).functor.obj K :
        CochainComplex (Mat_ (ShiftedDotted R k')) ℤ) =
          (ChainComplex.cochainComplexEquivalence _).functor.obj (h ▸ K) := by
    subst h
    rfl
  have hT : (Nat.zero_mul m ▸ ColouredTangleCategory.forget.obj T :
      CochainComplex (Mat_ (ShiftedDotted R 0)) ℤ) = _ := hcast _ _ (Nat.zero_mul m) _
  rw [hT]
  exact ⟨f.symm.cochainReading⟩

end Diagram.PD
