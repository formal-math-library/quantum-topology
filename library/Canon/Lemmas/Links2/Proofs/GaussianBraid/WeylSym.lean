import Canon.Lemmas.BraidRep.WeilTrace
import Canon.Published2.WeylOperator

/-!
# Weyl operators of the phase space over `ℤ/p`

The proofs on the Gaussian representation of the braid group use the Weyl operators of the points of
the phase space `(ℤ/p)ⁿ × (ℤ/p)ⁿ`, with the position first and the momentum second.
-/

namespace Published2.Links.WeylSym

/-- For every modulus `p` for which `2` is invertible, every character of `ℤ/p` and every point
`(q, m)` of the phase space `(ℤ/p)ⁿ × (ℤ/p)ⁿ`, the operator `BraidRep.weylSym` is the Weyl operator
that translates functions by `q` and multiplies with the character of `m`. -/
theorem weylSym_eq_weylOperator {p n : ℕ} [Invertible (2 : ZMod p)] (χ : AddChar (ZMod p) ℂ)
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    BraidRep.weylSym χ x = weylOperator χ x.2 x.1 := by
  have h : ⅟(2 : ZMod p) = 2⁻¹ :=
    invOf_eq_right_inv (ZMod.mul_inv_of_unit 2 (isUnit_of_invertible 2))
  refine LinearMap.ext fun f => funext fun v => ?_
  change χ (-(2⁻¹ * (x.2 ⬝ᵥ x.1))) * (χ (x.2 ⬝ᵥ v) * f (v - x.1)) =
    χ (x.2 ⬝ᵥ v - ⅟2 * (x.2 ⬝ᵥ x.1)) * f (v - x.1)
  rw [h, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_eq_sub]

end Published2.Links.WeylSym
