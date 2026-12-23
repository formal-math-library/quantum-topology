/-
The bounding pair map of genus one on a free group of rank four.
-/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The bounding pair map of genus one as an endomorphism

This file has no mention of surfaces or of Johnson values, so that variants of the definition of
the Johnson homomorphism can be tested against it.

## Main definitions

* `FurtherTheory.Johnson.pairMap`: the endomorphism.
-/

open scoped commutatorElement

noncomputable section

namespace FurtherTheory.Johnson

/-- The generators `a₁`, `a₂`, `b₁`, `b₂` in genus two. -/
abbrev gen (x : Fin 2 ⊕ Fin 2) : FreeGroup (Fin 2 ⊕ Fin 2) := FreeGroup.of x

/-- The bounding pair map of genus one: conjugation of the first handle by
`q = ⁅a₁, b₁⁆ a₂ b₂ a₂⁻¹`, with `a₂ ↦ ⁅a₁, b₁⁆ a₂` and `b₂` fixed. -/
def pairMap : FreeGroup (Fin 2 ⊕ Fin 2) →* FreeGroup (Fin 2 ⊕ Fin 2) :=
  let q := ⁅gen (.inl 0), gen (.inr 0)⁆ * (gen (.inl 1) * gen (.inr 1) * (gen (.inl 1))⁻¹)
  FreeGroup.lift (Sum.elim
    ![q * gen (.inl 0) * q⁻¹, ⁅gen (.inl 0), gen (.inr 0)⁆ * gen (.inl 1)]
    ![q * gen (.inr 0) * q⁻¹, gen (.inr 1)])

end FurtherTheory.Johnson
