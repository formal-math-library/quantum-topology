import Canon.Bridge.Proofs.Diagram.Unknotted
import Canon.Diagram.KnottednessProblem
import Canon.Lemmas.Links2.Proofs.Diagram.UnorientedCode
import Canon.Other.Proofs.Complexity.UnknotRecognition
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# The knottedness problem

`Canon.Complexity.knottednessLanguage` is the language of the codes, in bits, of the diagrams that
represent a non-trivial knot. The official `Diagram.knottednessProblem` is the set of the knot
diagrams, given by codes `Diagram.PD`, that are not unknotted. A code of the second kind is read as
one of the first kind by `Diagram.PD.toUnoriented`, and this carries the official problem onto the
language.

## Main results

* `Published2.Links.Knottedness.mem_knottednessProblem_iff`: the positive instances correspond.
* `Published2.Links.Knottedness.knottednessLanguage_eq`: the language consists of the codes of the
  positive instances of the official problem.
-/

namespace Published2.Links.Knottedness

open _root_.Diagram

/-- A code that is a knot diagram is a positive instance of the official knottedness problem exactly
when it is read as a diagram of a non-trivial knot in the sense of the proofs. -/
theorem mem_knottednessProblem_iff (D : {D : PD // D.IsKnotDiagram}) :
    D ∈ knottednessProblem ↔ D.1.toUnoriented.IsKnotted := by
  refine (not_congr PD.isUnknotted_iff_toUnoriented).trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨k, m, v, hv⟩ := D.1.isPlanar.exists_isDiagramOfPolygons
    obtain ⟨o, L, hL, -⟩ := hv.exists_isDiagramOf_ambientIsotopic
    have hk := PD.isKnotDiagram_iff_toUnoriented.1 D.2
    have hr := PD.exists_isDiagramOf_iff_represents.1 ⟨o, hL⟩
    exact ⟨hk, _, hr, fun hu => h ⟨hk, _, hr, hu⟩⟩
  · rintro ⟨hk, L, hL, hLu⟩ ⟨-, M, hM, hMu⟩
    exact hLu ((hL.isIsotopicUnoriented hM (hL.numComponents_eq.symm.trans hk)).trans hMu)

/-- Every diagram of a non-trivial knot in the sense of the proofs is read from a positive instance
of the official knottedness problem. -/
theorem exists_mem_knottednessProblem {D : Canon.UnorientedDiagram} (hD : D.IsKnotted) :
    ∃ P ∈ knottednessProblem, P.1.toUnoriented = D := by
  have hp : D.IsPlanar := hD.2.elim fun _ h => h.1.isPlanar
  obtain ⟨P, rfl⟩ : ∃ P : PD, P.toUnoriented = D :=
    ⟨_, Links.Diagram.toUnoriented_ofUnoriented D hp⟩
  exact ⟨⟨P, PD.isKnotDiagram_iff_toUnoriented.2 hD.1⟩, (mem_knottednessProblem_iff _).2 hD, rfl⟩

/-- The knottedness language of the proofs consists of the codes of the positive instances of the
official knottedness problem. -/
theorem knottednessLanguage_eq :
    Canon.Complexity.knottednessLanguage = Canon.Complexity.problemLanguage
      (fun D : {D : PD // D.IsKnotDiagram} => D.1.toUnoriented.code) (· ∈ knottednessProblem) := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨P, hP, rfl⟩ := exists_mem_knottednessProblem hD
    exact ⟨P, hP, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, (mem_knottednessProblem_iff P).1 hP, rfl⟩

end Published2.Links.Knottedness
