import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Trefoil.ColoredJones

/-!
# The trefoil code is the diagram of the right trefoil

The planar code `Canon.LinkDiagram.trefoil` lists three positive crossings and how their strands are
joined. It is a diagram of the official knot `Knot.rightTrefoil`, and up to isotopy of no other.

## Main results

* `Published3.Links.trefoil_represents_iff`: the knots of which the code is a diagram are the knots
  isotopic to the right trefoil.
* `Published3.Links.isDiagramOf_iff_isotopicB_rightTrefoil`: the same statement for the official
  oriented codes that translate to the trefoil code; there is such a code.
-/

noncomputable section

open scoped Manifold

namespace Published3.Links

/-- The trefoil code is a diagram of the right trefoil. -/
theorem trefoil_represents_rightTrefoil :
    Canon.LinkDiagram.trefoil.Represents Knot.rightTrefoil.toPeriodOne := by
  have h : Braid.IsClosure (Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true), (0, true)]))
      Knot.rightTrefoil := Braid.ClosedBraid.isClosure_rightTrefoil
  exact h.closureDiagram_represents.of_isIso Canon.Trefoil.trefoil_isIso_word.symm

/-- **The trefoil code is the diagram of the right trefoil**: a knot has the code as a diagram
exactly when it is isotopic to the right trefoil. -/
theorem trefoil_represents_iff
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    Canon.LinkDiagram.trefoil.Represents K.toPeriodOne ↔ K.IsotopicB Knot.rightTrefoil :=
  ⟨fun h => Knot.Link.isIsotopic_toPeriodOne_iff.1 (h.isIsotopic trefoil_represents_rightTrefoil),
    fun h => trefoil_represents_rightTrefoil.of_isIsotopic
      (Knot.Link.isIsotopic_toPeriodOne h.symm)⟩

/-- An official oriented code that translates to the trefoil code, up to the names of the
crossings, is a diagram of a knot exactly when the knot is isotopic to the right trefoil. -/
theorem isDiagramOf_iff_isotopicB_rightTrefoil {P : Diagram.PD} {o : P.Orientation}
    (h : (P.toLinkDiagram o).IsIso Canon.LinkDiagram.trefoil)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    P.IsDiagramOf o K ↔ K.IsotopicB Knot.rightTrefoil :=
  Diagram.PD.isDiagramOf_iff_represents.trans
    (Iff.trans ⟨fun h' => h'.of_isIso h, fun h' => h'.of_isIso h.symm⟩ trefoil_represents_iff)

/-- There is an official oriented code that translates to the trefoil code. -/
theorem exists_toLinkDiagram_isIso_trefoil :
    ∃ (P : Diagram.PD) (o : P.Orientation), (P.toLinkDiagram o).IsIso Canon.LinkDiagram.trefoil :=
  Diagram.PD.exists_toLinkDiagram_isIso_of_represents trefoil_represents_rightTrefoil

end Published3.Links
