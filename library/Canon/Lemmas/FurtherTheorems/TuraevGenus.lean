/-
Links of Turaev genus zero.
-/
import Canon.Knot.Alternating
import Canon.Knot.TuraevGenus
import Canon.Lemmas.Checks.CodeMoves.Reidemeister
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.StandardForms.TuraevGenusZero.Alternate

/-!
# Links of Turaev genus zero

A link with a diagram of Turaev genus zero has an alternating diagram, because Reidemeister moves
turn the first diagram into an alternating one and diagrams that are related by moves draw the same
links.  Conversely an alternating diagram has Turaev genus zero.

## Main results

* `FurtherTheorems.turaevGenus_eq_zero_iff_isAlternating`: a link in `ℝ³` has Turaev genus zero
  exactly when it is alternating.
-/

open Diagram
open scoped Manifold

namespace FurtherTheorems

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link in `ℝ³` has a diagram of Turaev genus zero exactly when it has an alternating
diagram. -/
theorem exists_isDiagramOf_turaevGenus_eq_zero_iff :
    (∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L ∧ P.turaevGenus = 0) ↔
      L.IsAlternating := by
  constructor
  · rintro ⟨P, o, h, hg⟩
    obtain ⟨Q, hQ, ha⟩ := StandardForms.TuraevGenusZero.exists_alternating_of_turaevGenus_eq_zero hg
    obtain ⟨q, hq⟩ :=
      (Checks.CodeMoves.exists_isDiagramOf_iff_of_reidemeisterEquivalent hQ).1 ⟨o, h⟩
    exact ⟨Q, q, hq, ha⟩
  · rintro ⟨P, o, h, ha⟩
    exact ⟨P, o, h, StandardForms.TuraevGenusZero.turaevGenus_eq_zero_of_isAlternating ha⟩

/-- A link in `ℝ³` has Turaev genus zero exactly when it is alternating. -/
theorem turaevGenus_eq_zero_iff_isAlternating
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.turaevGenus = 0 ↔ L.IsAlternating := by
  rw [← exists_isDiagramOf_turaevGenus_eq_zero_iff]
  obtain ⟨P, o, h⟩ := PD.exists_isDiagramOf_link L
  have hne : {g : ℕ | ∃ (P : PD) (o : P.Orientation),
      P.IsDiagramOf o L ∧ P.turaevGenus = (g : ℤ)} ≠ ∅ :=
    Set.Nonempty.ne_empty
      ⟨P.turaevGenus.toNat, P, o, h, (Int.toNat_of_nonneg P.turaevGenus_nonneg).symm⟩
  exact Nat.sInf_eq_zero.trans (or_iff_left hne)

end FurtherTheorems
