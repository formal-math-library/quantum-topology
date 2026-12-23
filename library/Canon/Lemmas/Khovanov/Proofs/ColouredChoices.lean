/-
The complex of a coloured link diagram does not depend on the places of its projectors.
-/
import Canon.Models.FurtherNotions.CutCable.ColouredMarks

/-!
# The places of the projectors of a coloured link

The complex of a coloured link diagram carries a projector at the cut point of each component.  Up
to homotopy equivalence other cut points give the same complex, and so do other marked points, and
coloured Khovanov homology is the same up to isomorphism.

## Main results

* `Diagram.PD.nonempty_homotopyEquiv_colouredComplex_of_cutPoints`: any two choices of cut points.
* `Diagram.PD.nonempty_homotopyEquiv_colouredComplex_of_markedPoints`: any marked points.
* `Diagram.PD.nonempty_iso_colouredHomology_of_cutPoints`: the homology.
-/

open BarNatan CategoryTheory FurtherNotions.CutCable

namespace Diagram.PD

variable (R : Type) [CommRing R] {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k)
  (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) {c : ComplexShape ℤ} (hc : StepsByOne c)

/-- **Any marked points**, at least one on each component, give the complex with one projector on
each component up to homotopy equivalence. -/
theorem nonempty_homotopyEquiv_colouredComplex_of_markedPoints (cut : P.CutPoints o)
    (Ω : Σ (r : ℕ) (l : Fin r → ℕ), MarkedPoints o (colourMult e n) l) :
    Nonempty (HomotopyEquiv (colouredComplex R e n hn cut hc)
      (colouredComplex R e n hn cut hc Ω)) :=
  nonempty_homotopyEquiv_colouredComplex_marks hn cut _ hc Ω

/-- **The choice of the cut points does not matter**: any two choices give homotopy equivalent
complexes of the coloured diagram. -/
theorem nonempty_homotopyEquiv_colouredComplex_of_cutPoints (cut cut' : P.CutPoints o) :
    Nonempty (HomotopyEquiv (colouredComplex R e n hn cut hc)
      (colouredComplex R e n hn cut' hc)) :=
  nonempty_homotopyEquiv_colouredComplex_of_markedPoints R e n hn hc cut
    ⟨k, n, cutMarks e n hn cut'⟩

/-- **Coloured Khovanov homology does not depend on the cut points.** -/
theorem nonempty_iso_colouredHomology_of_cutPoints (cut cut' : P.CutPoints o) (i j : ℤ) :
    Nonempty (colouredHomology R e n hn cut hc i j ≅ colouredHomology R e n hn cut' hc i j) := by
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  obtain ⟨E⟩ := nonempty_homotopyEquiv_colouredComplex_of_cutPoints R e n hn hc cut cut'
  exact ⟨((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval _)).mapHomotopyEquiv
    E).toHomologyIso _⟩

end Diagram.PD
