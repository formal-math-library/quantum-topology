/-
The coloured complexes of the diagrams of one framed tangle.
-/
import Canon.Lemmas.Homology.CochainReading
import Canon.Lemmas.StatementNotions.ColouredTangle.FramedInvariance
import Canon.Models.FurtherTheory.ColouredLink.MirrorMove

/-!
# Coloured complexes of framed tangles

With rising differentials the complex of a diagram with projectors on its arcs is the same, up to
homotopy equivalence, for any two diagrams of one tangle that have the same writhe.  With falling
differentials it is the dual of the complex of the mirror image, so it is the same as well.  Read in
the other direction, this is the coloured complex of the diagram.

## Main results

* `BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_projectorComplex_of_eqvGen`: differentials
  of either direction.
* `BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_colouredTangleComplex_of_eqvGen`: the
  coloured complex.
-/

open CategoryTheory FurtherTheory.CobordismDual FurtherTheory.ColouredLink

namespace BarNatan

/-- Over the zero ring all complexes are equivalent. -/
theorem nonempty_homotopyEquiv_of_subsingleton {R : Type} [CommRing R] [Subsingleton R] {k : ℕ}
    {c : ComplexShape ℤ} (K L : HomologicalComplex (Mat_ (ShiftedDotted R k)) c) :
    Nonempty (HomotopyEquiv K L) := by
  have h : ∀ {K L : HomologicalComplex (Mat_ (ShiftedDotted R k)) c} (f g : K ⟶ L), f = g :=
    fun {K L} f g => HomologicalComplex.hom_ext _ _ fun i => by
      funext x y
      have := Module.subsingleton R ((K.X i).X x ⟶ (L.X i).X y)
      exact Subsingleton.elim _ _
  exact ⟨⟨0, 0, .ofEq (h _ _), .ofEq (h _ _)⟩⟩

namespace OrientedTangleDiagram

variable {R : Type} [CommRing R] {m : ℕ} {s : List Bool} {T T' : OrientedTangleDiagram s}

/-- **Diagrams of one tangle with the same writhe** have equivalent complexes when projectors are put
on all arcs. -/
theorem nonempty_homotopyEquiv_projectorComplex_of_eqvGen {c : ComplexShape ℤ} (hc : StepsByOne c)
    (h : Relation.EqvGen (fun U U' => U.Iso U' ∨ RMove U U') T T')
    (hw : (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative) :
    Nonempty (HomotopyEquiv (projectorComplex R T m hc) (projectorComplex R T' m hc)) := by
  cases subsingleton_or_nontrivial R
  · exact nonempty_homotopyEquiv_of_subsingleton _ _
  -- rising differentials
  have up : ∀ (hu : StepsByOne (ComplexShape.up ℤ)) {T T' : OrientedTangleDiagram s},
      Relation.EqvGen (fun U U' => U.Iso U' ∨ RMove U U') T T' →
      (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative →
      Nonempty (HomotopyEquiv (projectorComplex R T m hu) (projectorComplex R T' m hu)) :=
    fun hu T T' h hw => by
      have hP := isCategorifiedProjector_categorifiedProjector R hu m
      rw [projectorComplex, projectorComplex, T.boxedTangleComplexAlong_up,
        T'.boxedTangleComplexAlong_up]
      exact StatementNotions.ColouredTangle.nonempty_homotopyEquiv_of_eqvGen
        (C := ⟨_, hP.boundedAbove⟩) ⟨_, hP, ⟨.refl _⟩⟩ h hw
  rcases hc with rfl | rfl
  · exact up _ h hw
  · have hu : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
    obtain ⟨f⟩ := up hu (T := mirror T) (T' := mirror T')
      (Quot.eqvGen_exact (congrArg (Quot.map mirror fun _ _ h => h.imp iso_mirror rMove_mirror)
        (Quot.eqvGen_sound h))) (by
        simp only [numPositive_mirror, numNegative_mirror]
        omega)
    obtain ⟨e⟩ := nonempty_homotopyEquiv_dualComplex_mirror (R := R) T hu (Or.inr rfl) m
    obtain ⟨e'⟩ := nonempty_homotopyEquiv_dualComplex_mirror (R := R) T' hu (Or.inr rfl) m
    exact ⟨(e.trans (dualHomotopyEquiv f.symm)).trans e'.symm⟩

/-- **The coloured complex is an invariant of framed tangles**: it is the same for diagrams of one
tangle that have the same writhe. -/
theorem nonempty_homotopyEquiv_colouredTangleComplex_of_eqvGen
    (h : Relation.EqvGen (fun U U' => U.Iso U' ∨ RMove U U') T T')
    (hw : (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative) :
    Nonempty (HomotopyEquiv (T.colouredTangleComplex R m) (T'.colouredTangleComplex R m)) :=
  (nonempty_homotopyEquiv_projectorComplex_of_eqvGen (Or.inr rfl) h hw).map (·.cochainReading)

end OrientedTangleDiagram

end BarNatan
