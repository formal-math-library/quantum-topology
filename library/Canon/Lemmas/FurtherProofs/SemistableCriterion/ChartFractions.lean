/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve

/-!
# Rational functions as fractions on a chart

A rational function on a curve with two affine charts is a quotient of functions on each chart.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_eq_div₀`,
  `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_eq_div₁`
-/

open TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField

variable {k K F : Type u} [Field k] [Field K] [Algebra k K] [Field F] [Algebra K F]
  {C : TwoChartCurve k} {ψ : K ⊗[k] C.A →ₐ[K] F}

/-- Rational functions are quotients of functions on the first chart. -/
theorem exists_eq_div₀ (hψ : IsFunctionField ψ) (z : F) :
    ∃ a b, z = ψ (C.res₀ K a) / ψ (C.res₀ K b) := by
  obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
  obtain ⟨n, a', ha : C.res₀ K a' = _⟩ := C.exists_pow_res₀ K a
  obtain ⟨m, b', hb : C.res₀ K b' = _⟩ := C.exists_pow_res₀ K b
  have h0 : ψ (C.coord K) ≠ 0 := ((C.coord K).isUnit.map ψ).ne_zero
  refine ⟨a' * (1 ⊗ₜ C.t) ^ m, b' * (1 ⊗ₜ C.t) ^ n, ?_⟩
  simp only [map_mul ψ, map_mul (C.res₀ K), map_pow, C.res₀_tmul_t, ha, hb]
  field_simp

/-- Rational functions are quotients of functions on the second chart. -/
theorem exists_eq_div₁ (hψ : IsFunctionField ψ) (z : F) :
    ∃ a b, z = ψ (C.res₁ K a) / ψ (C.res₁ K b) := by
  obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
  obtain ⟨n, a', ha : C.res₁ K a' = _⟩ := C.exists_pow_res₁ K a
  obtain ⟨m, b', hb : C.res₁ K b' = _⟩ := C.exists_pow_res₁ K b
  have h0 : ψ ↑(C.coord K)⁻¹ ≠ 0 := ((C.coord K)⁻¹.isUnit.map ψ).ne_zero
  refine ⟨a' * (1 ⊗ₜ C.s) ^ m, b' * (1 ⊗ₜ C.s) ^ n, ?_⟩
  simp only [map_mul ψ, map_mul (C.res₁ K), map_pow, C.res₁_tmul_s, ha, hb]
  field_simp

end ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField
