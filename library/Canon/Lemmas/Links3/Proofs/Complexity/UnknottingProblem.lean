import Canon.Bridge.Proofs.Diagram.Unknotted
import Canon.Diagram.UnknottingProblem
import Canon.Other.Proofs.Complexity.UnknotRecognition
import Canon.Other.Proofs.Lemmas.Complexity.DiagramEncoding
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# The unknotting problem

`Canon.Complexity.unknottingLanguage` is the set of the words of the unknotted diagrams, whose over
strands lie on the odd slots. The official `Diagram.unknottingProblem` is the set of the codes
`Diagram.PD` of the unknotted knot diagrams together with the crossing measure. Renaming the slots
carries the second set to the first, and the crossing measure of a diagram and the length of its
word bound each other polynomially.

## Main results

* `Published3.Links.unknottingLanguage_eq`: the instances with answer yes agree.
* `Published3.Links.unknottingProblem_size`: so do the sizes, up to a polynomial.
-/

namespace Published3.Links

open Diagram

/-- A planar code with over strands on the odd slots is the code of a diagram `Diagram.PD`. -/
theorem toUnoriented_ofUnoriented (U : Canon.UnorientedDiagram) (h : U.IsPlanar) :
    (PD.ofUnoriented U h).toUnoriented = U := by
  have hs : ∀ x, (PD.ofUnoriented U h).slotMap.symm x = x := fun x => Prod.ext rfl (sub_zero x.2)
  have hs' : ∀ x, (PD.ofUnoriented U h).slotMap x = x := fun x => Prod.ext rfl (add_zero x.2)
  obtain ⟨n, m, e, he, hne⟩ := U
  have key : (PD.ofUnoriented ⟨n, m, e, he, hne⟩ h).toUnoriented.edge = e :=
    Equiv.ext fun x => (hs _).trans (congrArg e (hs' x))
  unfold PD.toUnoriented at key ⊢
  congr

/-- **The instances with answer yes agree.** The unknotting language consists of the words of the
diagrams on which the answer of the official unknotting problem is yes. -/
theorem unknottingLanguage_eq : Canon.Complexity.unknottingLanguage =
    (fun D : PD => D.toUnoriented.code) '' unknottingProblem.1 := by
  have hyes : ∀ D : PD, D ∈ unknottingProblem.1 ↔ D.toUnoriented.IsUnknotted := fun D =>
    ⟨fun h => PD.isUnknotted_iff_toUnoriented.1 h.2, fun h =>
      ⟨PD.isKnotDiagram_iff_toUnoriented.2 h.1, PD.isUnknotted_iff_toUnoriented.2 h⟩⟩
  ext w
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨L, hL, -⟩ := hU.2
    have h := toUnoriented_ofUnoriented U hL.isPlanar
    exact ⟨PD.ofUnoriented U hL.isPlanar, (hyes _).2 (h.symm ▸ hU),
      congrArg Canon.UnorientedDiagram.code h⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨D.toUnoriented, (hyes D).1 hD, rfl⟩

/-- **The sizes agree up to a polynomial.** The size of an instance of the official problem is at
most twice the length of its word, which is at most quadratic in that size. -/
theorem unknottingProblem_size (D : PD) :
    unknottingProblem.2 D ≤ 2 * D.toUnoriented.code.length ∧
      (D.toUnoriented.code.length : ℤ) ≤
        16 * (unknottingProblem.2 D + 1) ^ 2 + 38 * (unknottingProblem.2 D + 1) + 1 := by
  have hm : unknottingProblem.2 D = D.numCrossings + (D.numPieces + D.loops) - 1 := rfl
  have h₁ : D.numCrossings + D.loops ≤ D.toUnoriented.code.length :=
    D.toUnoriented.add_le_length_code
  have h₂ : D.toUnoriented.code.length ≤ 2 * D.loops + 1 + 4 * D.numCrossings *
      (4 * D.numCrossings.size + 9) := D.toUnoriented.length_code_le
  have h₃ := PD.numPieces_le (D := D)
  have h₄ : D.numCrossings.size ≤ D.numCrossings := Nat.size_le.2 Nat.lt_two_pow_self
  have h₅ : D.toUnoriented.code.length ≤ 16 * (D.numCrossings + (D.numPieces + D.loops)) ^ 2 +
      38 * (D.numCrossings + (D.numPieces + D.loops)) + 1 := by
    have h₆ := Nat.mul_le_mul_left (4 * D.numCrossings) (Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 h₄) 9)
    nlinarith [Nat.zero_le (D.numPieces + D.loops), Nat.zero_le D.numCrossings]
  rw [hm, sub_add_cancel]
  exact ⟨by omega, by exact_mod_cast h₅⟩

end Published3.Links
