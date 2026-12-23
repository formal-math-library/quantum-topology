/-
Left integrals on a Hopf algebra and the character they determine.
-/
import Canon.Hopf.Modulus
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Integral

/-!
# Integrals on a Hopf algebra and the distinguished character

`Canon.IsLeftIntegral χ` is the official `Hopf.IsLeftIntegralOn k χ`.  A non-zero left integral `χ`
on a finite-dimensional Hopf algebra gives the character `h ↦ χ (Λ h)`, where `Λ` is the element
with `χ (y Λ) = ε y`.  It is the distinguished character of the Hopf algebra in the official sense,
and the only one.

## Main results

* `Published3.Links.isLeftIntegral_iff`: the two notions of a left integral on a bialgebra.
* `Published3.Links.isDistinguishedCharacter_iff`: the character of any non-zero left integral is
  the one distinguished character.
-/

namespace Published3.Links

/-- **The left integrals on a bialgebra are the official ones**, over every commutative
semiring. -/
theorem isLeftIntegral_iff {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
    (χ : H →ₗ[k] k) : Canon.IsLeftIntegral χ ↔ Hopf.IsLeftIntegralOn k χ :=
  Iff.rfl

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {χ : H →ₗ[k] k}

/-- **The modular character is the official distinguished character.**  On a finite-dimensional
Hopf algebra over a field a character is distinguished exactly when it is the modular character of
a given non-zero left integral. -/
theorem isDistinguishedCharacter_iff (hχ : Canon.IsLeftIntegral χ) (hne : χ ≠ 0) (α : H →ₐ[k] k) :
    Hopf.IsDistinguishedCharacter k α ↔ α = hχ.modularCharacter hne := by
  constructor
  · rintro ⟨Λ, hΛ0, hΛ, h⟩
    refine AlgHom.ext fun x => smul_left_injective k hΛ0 ?_
    have e := hχ.eq_smul_integralElement hne hΛ
    change α x • Λ = hχ.modularCharacter hne x • Λ
    rw [← h x, e, smul_mul_assoc, hχ.integralElement_mul_eq hne x, smul_comm]
  · rintro rfl
    refine ⟨hχ.integralElement hne, fun h0 => ?_, hχ.mul_integralElement hne,
      hχ.integralElement_mul_eq hne⟩
    have h := hχ.apply_mul_integralElement hne 1
    rw [h0, mul_zero, map_zero, Bialgebra.counit_one] at h
    exact zero_ne_one h

end Published3.Links
