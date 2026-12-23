/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.LocusCharacters

/-!
# The twists of the unit

On the zeros of the equations of the unit `u = g₁⁻¹ g₂` is upper triangular, so each of its diagonal
entries is an invertible function there, on which the group acts by a character.  So the unit stays
the same, up to homotopy, under the twist by this character.

## Main results

* `FurtherTheory.nonempty_iso_twist_unit`: the twist of the unit is the unit.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

/-- The twist of the unit by the character of a diagonal entry of `u` is the unit. -/
theorem nonempty_iso_twist_unit
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (i : Fin n) :
    Nonempty ((homotopyClass n).obj ((characterTwist ((diagonalCharacter i).comp (strongProj _ n 2))
      (diagonalCharacter_mem i).2.1).obj U) ≅ (homotopyClass n).obj U) :=
  have hU' : IsKoszulStabilisation unitRow unitRowWeight (fun s => unitBottomCharacter n s)
    (lowerCount n) U := by rwa [coe_unitBottomCharacter]
  nonempty_iso_of_unitRow unitBottomCharacter_mem.1 (diagonalCharacter_mem i).1
    (diagonalCharacter_mem_unitLocus i) hU'
    (isKoszulStabilisation_characterTwist (diagonalCharacter_mem i) hU')

end FurtherTheory
