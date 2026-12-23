/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.LiftingCochain
import Canon.FurtherNotions.TwistingClass

/-!
# Normalised cochains of a lifting class

## Main results

* `Supplements.IsLiftingClass.exists_isLiftingCochain`: the cochains of a lifting class can be
  normalised at the identity.
-/

open AlgebraicTopology

noncomputable section

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Q Y : Type}
  [TopologicalSpace Q] [TopologicalSpace Y] {q : C(Q, Y)} {a : C(Q × StrongUnitary H, Q)}
  {c : singularCohomologyB ℤ Y ℤ 3}

/-- The cochains of a lifting class can be **normalised** at the identity. -/
theorem IsLiftingClass.exists_isLiftingCochain (h : IsLiftingClass q a c) (ha : IsFrameAction a) :
    ∃ (ω : singularCocyclesB ℤ Y ℤ 3) (β : singularCochain Q ℤ 2)
      (α : singularCochain (Q × StrongUnitary H) ℤ 1), Submodule.Quotient.mk ω = c ∧
      singularCoboundary ℤ Q ℤ 2 β = singularCochainMap ℤ ℤ 3 q ω ∧ IsLiftingCochain a β α := by
  obtain ⟨ω, β, α, hω, hβ, hα, h₁⟩ := h
  obtain ⟨α', h'⟩ := Supplements.exists_isLiftingCochain ha hα h₁
  exact ⟨ω, β, α', hω, hβ, h'⟩

end Supplements
