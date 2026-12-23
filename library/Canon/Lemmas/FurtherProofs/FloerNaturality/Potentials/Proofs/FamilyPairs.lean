/-
Pairs of families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SidedFamilies

/-!
# Pairs of families of circles

Two of several families of circles on the surface of a pointed diagram form a pointed diagram.

## Main definitions

* `FurtherProofs.FloerNaturality.AreFamilies.pair`: the pointed diagram.
-/

open Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram}

/-- The pointed diagram of two of the families. -/
abbrev AreFamilies.pair {N : ℕ} {c : Fin N → CircleFamily E} (h : AreFamilies E c) {i j : Fin N}
    (hij : i ≠ j) : PointedDiagram :=
  h.multi.pair i j hij

/-- Two indices. -/
theorem injective_pair {N : ℕ} {i j : Fin N} (hij : i ≠ j) : Injective ![i, j] := fun a b h => by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hij | exact absurd h hij.symm

/-- Two of the values. -/
theorem comp_pair {N : ℕ} {α : Type*} (c : Fin N → α) (i j : Fin N) :
    c ∘ ![i, j] = ![c i, c j] := by
  funext a
  fin_cases a <;> rfl

end FurtherProofs.FloerNaturality
