/-
Integrals on a bialgebra: the version of the proofs and the official one.
-/
import Canon.Hopf.Integral
import Canon.Other.Proofs.HopfAlgebra.Integral

/-!
# Integrals on a bialgebra

A right integral on a bialgebra `H` is a linear form `χ` with `∑ χ(x₁) x₂ = χ(x) 1` for all `x`,
and a left integral one with `∑ x₁ χ(x₂) = χ(x) 1`.  The proofs and the official definitions
state the same two conditions, over every commutative semiring.

## Main results

* `Published2.Links.Hopf.isRightIntegral_iff`, `Published2.Links.Hopf.isLeftIntegral_iff`.
-/

namespace Published2.Links.Hopf

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] (χ : H →ₗ[k] k)

/-- A linear form on a bialgebra is a right integral in the sense of the proofs exactly when it is
an official right integral on the bialgebra. -/
theorem isRightIntegral_iff : Canon.IsRightIntegral χ ↔ _root_.Hopf.IsRightIntegralOn k χ :=
  Iff.rfl

/-- A linear form on a bialgebra is a left integral in the sense of the proofs exactly when it is
an official left integral on the bialgebra. -/
theorem isLeftIntegral_iff : Canon.IsLeftIntegral χ ↔ _root_.Hopf.IsLeftIntegralOn k χ :=
  Iff.rfl

end Published2.Links.Hopf
