/-
Thinness of quasi-alternating links.
-/
import Canon.Knot.QuasiAlternating
import Canon.Lemmas.Khovanov.Thin.Links

/-!
# The bracket homology of a quasi-alternating link

Every diagram of a quasi-alternating link has a nonzero sum at minus one and bracket homology
on the two diagonals given by its corner signature, over every commutative ring.  The proof is
an induction over the definition: the unknot has this property, all diagrams of a link have it
together, and a crossing at which the determinant is additive passes it on.

## Main results

* `KhovanovB.thin_of_isQuasiAlternating`.
-/

open scoped Manifold
open Diagram Goeritz

namespace KhovanovB

universe u

/-- A link with a diagram that has a crossing has a component. -/
theorem pos_of_crossing_isDiagramOf {k : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {P : PD} {o : P.Orientation}
    (c : P.Crossing) (h : P.IsDiagramOf o L) : 0 < k := by
  obtain ⟨E, hE, -⟩ := h
  rw [← hE.numComponents_eq, ← P.card_component]
  exact Fintype.card_pos_iff.2 ⟨P.componentOf (c, 0)⟩

/-- A link with a diagram and a nonzero determinant has a component. -/
theorem pos_of_isQuasiAlternating {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsQuasiAlternating) : 0 < n := by
  cases hL with
  | unknot => exact one_pos
  | smoothing c hP => exact pos_of_crossing_isDiagramOf c hP

/-- **Quasi-alternating links are thin.**  Every diagram of a quasi-alternating link has a nonzero
sum at minus one and bracket homology on the two diagonals given by the corner signature. -/
theorem thin_of_isQuasiAlternating (R : Type u) [CommRing R] {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsQuasiAlternating)
    {Q : PD} {q : Q.Orientation} (hQ : Q.IsDiagramOf q L) :
    oneCircleSum Q ≠ 0 ∧
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠ cornerSig Q - Q.numCrossings - 2 →
        2 * (j - 2 * i) ≠ cornerSig Q - Q.numCrossings + 2 →
          Subsingleton (bracketHomology R Q i j) := by
  induction hL generalizing Q q with
  | unknot hK => exact thin_of_isotopicB_unknot R hK hQ
  | @smoothing n n₀ n₁ L L₀ L₁ P o c o₀ o₁ d₀ d₁ hP h₀ h₁ hL₀ hL₁ hd₀ hd₁ _ _ hd ih₀ ih₁ =>
    refine thin_congr R (pos_of_crossing_isDiagramOf c hP) hP hQ (thin_of_resolve R c ?_ ?_)
    · rw [norm_oneCircleSum_eq_of_isDeterminant (pos_of_crossing_isDiagramOf c hP) hP hd,
        norm_oneCircleSum_eq_of_isDeterminant (pos_of_isQuasiAlternating hL₀) h₀ hd₀,
        norm_oneCircleSum_eq_of_isDeterminant (pos_of_isQuasiAlternating hL₁) h₁ hd₁, Nat.cast_add]
    · intro b
      cases b
      · exact ih₀ h₀
      · exact ih₁ h₁

end KhovanovB
