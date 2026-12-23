/-
Sums of root exponents and official products of the monomials `A`.
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.RootExponents
import Canon.Published2.QCharacter.Monomials

/-!
# Sums of root exponents and products of the monomials `A`

The proofs add the exponents of the monomials `A_{i,a}` with natural multiplicities. The result is
the exponent of the official product of powers of the `A_{i,a}`, whose exponents may be any
integers.

## Main statements

* `Published2.Links.QuantumAffine.rootSum_eq_aMonomial`.
-/

open QuantumAffine QuantumGroup

namespace Published2.Links.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The sum of the root exponents with the multiplicities `s` is the exponent of the official
product of the powers `A_{i,a} ^ s (i, a)`. -/
theorem rootSum_eq_aMonomial (s : I × ℂˣ →₀ ℕ) : rootSum (fun i j => C.cartan i j) C.d q s =
    Published2.QCharacter.aMonomial C q (s.mapRange Nat.cast Nat.cast_zero) := by
  have h : rootSum (fun i j => C.cartan i j) C.d q = (Published2.QCharacter.aMonomial C q).comp
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)) :=
    Finsupp.addHom_ext fun p n => by
      rw [rootSum_single, AddMonoidHom.comp_apply, Finsupp.mapRange.addMonoidHom_apply,
        Finsupp.mapRange_single, Published2.QCharacter.aMonomial, Finsupp.liftAddHom_apply_single]
      exact (natCast_zsmul _ n).symm
  exact DFunLike.congr_fun h s

end Published2.Links.QuantumAffine
