/-
The strut in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.JacobiDiagrams.OpenDiagrams
import Canon.Other.Proofs.Lemmas.FiniteType.Strut.Series

/-!
# Struts

The class `Canon.FiniteType.strutClass R x y` of the proofs, of the open diagram that is one edge
with ends of the colours `x` and `y`, is the official `FiniteTypeFoundations.DiagramSpace.strut`.

## Main statement

* `Published2.Links.OpenDiagrams.toDiagramSpace_strutClass`
-/

noncomputable section

open Jacobi FiniteTypeFoundations Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.OpenDiagrams

universe u

/-- The strut of the proofs is the official strut, for any two colours, equal or not: the inclusion
of the open diagrams of the proofs into the official coloured diagrams takes the one to the
other. -/
theorem toDiagramSpace_strutClass (R : Type u) [CommRing R] {C : Type} (x y : C) :
    toDiagramSpace R (Skeleton.strands 0) C (strutClass R x y) = DiagramSpace.strut R x y := by
  let g : Fin 2 ≃ Jacobi.Tip (struts x y 1) := (Equiv.emptySum _ _).symm
  refine (toDiagramSpace_mk (X := Skeleton.strands 0) (struts x y 1) _).trans (Eq.trans ?_
    (DiagramSpace.of_map SmallDiagram.strut.graph (Equiv.equivOfIsEmpty Empty (Fin 0)) g
    ![x, y] (placeColour (X := Skeleton.strands 0) ∘ Jacobi.site (struts x y 1)) fun l => ?_))
  · refine congrArg (fun G => DiagramSpace.of R G _) (Diagram.ext fun a => ?_)
    obtain ⟨a, rfl⟩ := (strutsEnd_bijective 1).2 a
    refine (mate_struts a).trans ?_
    rcases a with a | a
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      rfl
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      rfl
  · fin_cases l <;> rfl

end Published2.Links.OpenDiagrams
