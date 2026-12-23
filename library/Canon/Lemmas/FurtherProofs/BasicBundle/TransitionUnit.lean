/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.SmoothReduced
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The unit between two words of one bundle

## Main results

* `Algebra.Smooth.dvd_of_pow_dvd_pow`: roots of quotients in a smooth algebra.
* `HopfAlgebra.CellDatum.exists_unit_of_factor`: the values of the vacua at two words of one bundle
  differ by the powers of one unit.
-/

noncomputable section

open HopfAlgebra LieAlgebra.AffineLaurent TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped nonZeroDivisors

/-- In a smooth algebra over a field an element divides another one if a power of it divides the
same power of the other one. -/
theorem Algebra.Smooth.dvd_of_pow_dvd_pow (k : Type*) [Field k] {R : Type*} [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] {a b : R} {m : ℕ} (hm : m ≠ 0) (h : a ^ m ∣ b ^ m) :
    a ∣ b := by
  rw [← Ideal.mem_span_singleton]
  refine Ideal.mem_of_localization_maximal fun p hp => ?_
  have := isRegularRing k R
  have : IsRegularLocalRing (Localization.AtPrime p) := isRegularRing_iff.1 this p
  have := IsRegularLocalRing.isDomain (Localization.AtPrime p)
  have := uniqueFactorizationMonoid_atPrime k R p
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
    ← IsIntegrallyClosed.pow_dvd_pow_iff hm, ← map_pow, ← map_pow]
  exact map_dvd _ h

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {C : TwoChartCurve ℂ} (E : C.Disc)

/-- Words over a smooth algebra that glue isomorphic bundles: the values of all vacua of all levels
differ by the powers of one unit, if this is so over the complex numbers and the values of one
vacuum of positive level differ by a unit. -/
theorem exists_unit_of_factor
    (hfac : ∀ w w' : List (ι × ℂ ⊗[ℂ] C.A), C.GluesSame (D.word w) (D.word w') →
      ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ φ ∈ N.vacua E,
        N.value E φ w = c ^ ℓ * N.value E φ w')
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] {w w' : List (ι × R ⊗[ℂ] C.A)}
    (h : C.GluesSame (D.word w) (D.word w')) (N₁ : D.VacuumModule hκ hκs 1)
    {φ : Module.Dual ℂ N₁.V} (hφ : φ ∈ N₁.vacua E) (hφ₀ : N₁.value E φ w' ∈ R⁰) {m : ℕ}
    (hm : m ≠ 0) (N : D.VacuumModule hκ hκs m) {ψ : Module.Dual ℂ N.V} (hψ : ψ ∈ N.vacua E)
    (hψ₀ : N.value E ψ w' ∈ R⁰) {u : Rˣ} (hu : N.value E ψ w = u * N.value E ψ w') :
    ∃ c : Rˣ, c ^ m = u ∧ ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ φ ∈ N.vacua E,
      N.value E φ w = c ^ ℓ * N.value E φ w' := by
  have hp : ∀ p : R →ₐ[ℂ] ℂ, ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ φ ∈ N.vacua E,
      p (N.value E φ w) = c ^ ℓ * p (N.value E φ w') := fun p => by
    have h1 := h.map p
    rw [D.map_word, D.map_word] at h1
    obtain ⟨c, hc⟩ := hfac _ _ h1
    exact ⟨c, fun ℓ N φ hφ => by simpa only [N.value_map] using hc ℓ N φ hφ⟩
  have h0 : ∀ a b : R, (∀ p : R →ₐ[ℂ] ℂ, p a = p b) → a = b := fun a b hab => sub_eq_zero.1
    (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun p => by
      rw [map_sub, hab, sub_self])
  have h1 : N₁.value E φ w ^ m = u * N₁.value E φ w' ^ m :=
    (mul_cancel_right_mem_nonZeroDivisors hψ₀).1 (h0 _ _ fun p => by
      obtain ⟨c, hc⟩ := hp p
      have h2 := hc m N ψ hψ
      rw [hu, map_mul] at h2
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, hc 1 N₁ φ hφ]
      linear_combination -(p (N₁.value E φ w') ^ m) * h2)
  obtain ⟨c, hc⟩ := Algebra.Smooth.dvd_of_pow_dvd_pow ℂ hm (a := N₁.value E φ w')
    (b := N₁.value E φ w) ⟨u, by rw [h1, mul_comm]⟩
  have h2 : c ^ m = u := (mul_cancel_left_mem_nonZeroDivisors (pow_mem hφ₀ m)).1 (by
    rw [← mul_pow, ← hc, h1, mul_comm])
  obtain ⟨c, rfl⟩ := (isUnit_pow_iff hm).1 (h2 ▸ u.isUnit)
  refine ⟨c, Units.ext h2, fun ℓ N₂ φ₂ hφ₂ =>
    (mul_cancel_right_mem_nonZeroDivisors (pow_mem hφ₀ ℓ)).1 (h0 _ _ fun p => ?_)⟩
  obtain ⟨d, hd⟩ := hp p
  have h3 := hd 1 N₁ φ hφ
  rw [hc, map_mul, pow_one] at h3
  have h4 := congrArg (· ^ ℓ) h3
  simp only [mul_pow] at h4
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, hd ℓ N₂ φ₂ hφ₂]
  linear_combination -p (N₂.value E φ₂ w') * h4

end HopfAlgebra.CellDatum
