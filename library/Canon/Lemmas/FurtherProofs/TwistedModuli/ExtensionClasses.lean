/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Coefficients
import Canon.Lemmas.FurtherProofs.TwistedModuli.Extensions

/-!
# The classes of the extensions of a line bundle by a trivial bundle

The functions on the overlap of the charts of a curve, modulo those that come from the charts, form
a finite-dimensional space.

## Main results

* `TwistedModuli.exists_isComplementBasis`
-/

open ClassicalLanglands.Picard ClassicalLanglands.DetCohomology.Lattice

namespace TwistedModuli

universe u

variable {k : Type u} [Field k] {C : TwoChartCurve k}

/-- **The classes of extensions form a finite-dimensional space.** -/
theorem exists_isComplementBasis {τ : C.A} (hτ : IsUnit τ) :
    ∃ (N : ℕ) (w : Fin N → C.A), IsComplementBasis τ w := by
  obtain ⟨mod₀, tow₀, fin₀, -, hX₀⟩ :=
    TwoChartCurve.exists_polynomialModule C.finite₀ C.transcendental₀
  obtain ⟨mod₁, tow₁, -, -, hX₁⟩ :=
    TwoChartCurve.exists_polynomialModule C.finite₁ C.transcendental₁
  obtain ⟨τ, rfl⟩ := hτ
  let ι₀ := LinearMap.mulLeft k (τ : C.A) ∘ₗ C.i₀.toLinearMap
  have hpow (n : ℕ) (a : C.A) : (C.overlapShift ^ (n : ℤ)) a = C.i₀ C.t ^ n * a := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, zpow_add, zpow_one, LinearEquiv.mul_apply, ih, pow_succ, mul_assoc]
      rfl
  have hpow' (n : ℕ) (a : C.A) : (C.overlapShift.symm ^ (n : ℤ)) a = C.i₁ C.s ^ n * a := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, zpow_add, zpow_one, LinearEquiv.mul_apply, ih, pow_succ, mul_assoc]
      rfl
  have h₀ : IsChart C.overlapShift ι₀ := by
    refine ⟨fun p => ?_, fun a b hab => C.injective₀ (τ.isUnit.mul_right_injective hab),
      fun a => ?_⟩
    · rw [hX₀]
      simp only [ι₀, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        map_mul]
      exact mul_left_comm _ _ _
    · obtain ⟨n, b, hb⟩ := C.exists_pow₀ (↑τ⁻¹ * a)
      refine ⟨n, b, (congrArg ((τ : C.A) * ·) hb).trans ?_⟩
      rw [hpow, mul_left_comm, ← mul_assoc (τ : C.A), Units.mul_inv, one_mul]
  have h₁ : IsChart C.overlapShift.symm C.i₁.toLinearMap := by
    refine ⟨fun p => ?_, C.injective₁, fun a => ?_⟩
    · rw [hX₁, AlgHom.toLinearMap_apply, map_mul]
      rfl
    · obtain ⟨n, b, hb⟩ := C.exists_pow₁ a
      exact ⟨n, b, hb.trans (hpow' n a).symm⟩
  obtain ⟨n, ψ, hψ⟩ := exists_surjective_coprod h₀ h₁
  let S := LinearMap.range (ι₀.coprod C.i₁.toLinearMap)
  have : Module.Finite k (C.A ⧸ S) := by
    refine Module.Finite.of_surjective (S.mkQ ∘ₗ ψ) fun q => ?_
    obtain ⟨a, rfl⟩ := S.mkQ_surjective q
    obtain ⟨⟨p, c⟩, rfl⟩ := hψ a
    refine ⟨c, ((Submodule.Quotient.eq S).2 ?_).symm⟩
    rw [LinearMap.coprod_apply, add_sub_cancel_right]
    exact ⟨p, rfl⟩
  let b := Module.finBasis k (C.A ⧸ S)
  choose w hw using fun i => S.mkQ_surjective (b i)
  have key (a : C.A) (x : Fin (Module.finrank k (C.A ⧸ S)) → k) :
      (∃ a₀ a₁, a = ∑ i, x i • w i + C.i₁ a₁ + τ * C.i₀ a₀) ↔ ∑ i, x i • b i = S.mkQ a := by
    simp_rw [← hw, ← map_smul, ← map_sum]
    refine Iff.trans ⟨?_, ?_⟩ (Submodule.Quotient.eq S).symm
    · rintro ⟨a₀, a₁, rfl⟩
      exact ⟨(-a₀, -a₁), by simp [ι₀]; ring⟩
    · rintro ⟨⟨a₀, a₁⟩, h⟩
      refine ⟨-a₀, -a₁, ?_⟩
      have h : τ * C.i₀ a₀ + C.i₁ a₁ = ∑ i, x i • w i - a := h
      rw [map_neg, map_neg, mul_neg]
      linear_combination h
  refine ⟨_, w, fun a => ⟨b.repr (S.mkQ a), ?_, fun x hx => ?_⟩⟩
  · exact (key _ _).2 (b.sum_repr _)
  · have h := (key _ _).1 hx
    rw [← h, b.repr_sum_self]

end TwistedModuli
