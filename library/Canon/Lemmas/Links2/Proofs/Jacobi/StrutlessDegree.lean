/-
The strutless graphs of one degree in the proofs and in the official notion.
-/
import Canon.Lemmas.Aarhus.SurgeryIntegral
import Canon.Lemmas.Jacobi.Invariance.InsertBlock
import Canon.Published2.JacobiDiagram.StrutlessPart

/-!
# The strutless part of a degree

The combinations of strutless graphs of one degree in the rational surgery formula are the official
ones, over every commutative ring.

## Main results

* `Published2.Links.Jacobi.strutlessDegreeSpan_eq`
-/

open Jacobi

namespace Published2.Links.Jacobi

/-- **The strutless parts agree.** -/
theorem strutlessDegreeSpan_eq (R : Type*) [CommRing R] (d : ℕ) :
    FullOpenSpace.strutlessDegreeSpan R d = JacobiDiagram.strutlessPart R d := by
  refine congrArg (Submodule.span R) (Set.ext fun x => exists_congr fun a => exists_congr fun b =>
    exists_congr fun G => and_congr ?_ (and_congr ?_ ?_))
  · refine forall_congr' fun l => ?_
    rcases h : G.pair (Sum.inr l) with p | l'
    · simp
    · simp
  · obtain ⟨k, hk⟩ := Invariance.even_card_vertices G
    rw [JacobiDiagram.degree, Nat.card_fin, Nat.card_fin]
    omega
  · rw [FullOpenSpace.cls_fin]

end Published2.Links.Jacobi
