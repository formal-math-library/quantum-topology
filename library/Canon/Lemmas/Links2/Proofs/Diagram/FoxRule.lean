/-
The rule of a Fox colouring at a crossing.
-/
import Canon.Lemmas.Diagram.FoxColouringMoves

/-!
# The rule of a Fox colouring

The proof that the number of Fox colourings is an invariant states the condition on the colours at a
crossing in two forms: at a single dart, and for the four colours around the crossing.  Either form
is the condition of the official Fox colourings: for every diagram and every modulus the colours of
the darts of an official colouring are the functions that are constant on the edges and satisfy the
rule everywhere.

## Main results

* `Published2.Links.Diagram.exists_dart_eq_iff_foxRule`: the rule at the darts.
* `Published2.Links.Diagram.exists_dart_eq_iff_crossingRule`: the rule at the crossings.
-/

open _root_.Diagram _root_.Diagram.PD

namespace Published2.Links.Diagram

variable {D : PD} {p : ℕ}

/-- **The rule at a dart.**  A function on the darts of a diagram gives the colours of an official
Fox colouring exactly when it is constant on the edges and satisfies the rule of the proofs at every
dart. -/
theorem exists_dart_eq_iff_foxRule {κ : D.Dart → ZMod p} :
    (∃ c : D.FoxColouring p, c.dart = κ) ↔
      (∀ d, κ (D.edge d) = κ d) ∧ ∀ d, D.FoxRule κ d := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.dart_edge, fun d => ⟨c.dart_opp d, c.dart_add d⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨κ, 0, h, fun d => (h' d).1, fun d => (h' d).2⟩, rfl⟩

/-- **The rule at a crossing.**  A function on the darts of a diagram gives the colours of an
official Fox colouring exactly when it is constant on the edges and at every crossing the colours of
the four darts, counted from the first one, satisfy the rule of the proofs. -/
theorem exists_dart_eq_iff_crossingRule {κ : D.Dart → ZMod p} :
    (∃ c : D.FoxColouring p, c.dart = κ) ↔ (∀ d, κ (D.edge d) = κ d) ∧
      ∀ c, CrossingRule (D.isOver (c, 0)) (κ (c, 0)) (κ (c, 1)) (κ (c, 2)) (κ (c, 3)) := by
  rw [exists_dart_eq_iff_foxRule]
  refine and_congr_right fun _ => Prod.forall.trans (forall_congr' fun c => ?_)
  exact D.forall_foxRule_iff_crossingRule κ c 0

end Published2.Links.Diagram
