/-
Coloured complexes of tangles for any model of the projector.
-/
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedEquiv
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.Lemmas.Homology.CochainReading

/-!
# Any model of the projector gives the coloured complex

The coloured complex of a tangle diagram is made with one chosen categorified projector. Any complex
that is homotopy equivalent to a categorified projector gives a homotopy equivalent complex.

## Main results

* `BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_colouredTangleComplex_of_model`
-/

open CategoryTheory

namespace BarNatan.OrientedTangleDiagram

variable {R : Type} [CommRing R] {s : List Bool}

/-- **Any model of the projector will do.** If `C` is homotopy equivalent to a categorified
projector, then the complex of the tangle diagram `T` with `C` in its boxes, read with differentials
that raise the degree, is homotopy equivalent to the coloured complex. -/
theorem nonempty_homotopyEquiv_colouredTangleComplex_of_model (T : OrientedTangleDiagram s) (m : ℕ)
    {C Q : ChainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ} (hC : boundedAbove C)
    (hQ : IsCategorifiedProjector (Or.inr rfl) Q) (e : HomotopyEquiv C Q) :
    Nonempty (HomotopyEquiv ((ChainComplex.cochainComplexEquivalence _).functor.obj
      (T.boxedTangleComplexAlong R m (Or.inr rfl) C hC)) (T.colouredTangleComplex R m)) := by
  obtain ⟨g⟩ := hQ.nonempty_homotopyEquiv (isCategorifiedProjector_categorifiedProjector R _ m)
  have hG := boundedAbove_readAlong_cabledCrossing R (c := ComplexShape.down ℤ) (Or.inr rfl) m
  have hP := boundedAbove_categorifiedProjector R (c := ComplexShape.down ℤ) (Or.inr rfl) m
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_shiftedComplex
    (ShiftedDotted.shiftBy R (s.length * m) ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative)))
    ((ComplexShape.down ℤ).next 0 * -((m * m : ℤ) * T.numNegative)) (Or.inr rfl)
    (nonempty_homotopyEquiv_boundedAboveOperation (T.boundedAbove_colouredHoles R m _ C hG hC)
      (T.boundedAbove_colouredHoles R m _ _ hG hP)
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (T.isDrawable_colouredArcs m)) (Or.inr rfl) fun
      | Sum.inl _ => ⟨.refl _⟩
      | Sum.inr _ => ⟨e.trans g⟩)
  exact ⟨φ.cochainReading⟩

end BarNatan.OrientedTangleDiagram
