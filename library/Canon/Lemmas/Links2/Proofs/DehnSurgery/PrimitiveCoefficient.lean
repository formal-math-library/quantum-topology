/-
Primitive Dehn surgery coefficients in the two forms.
-/
import Canon.Other.Proofs.Manifold.DehnSurgeryCoefficient
import Canon.Published2.DehnFilling.Coefficient

/-!
# Primitive Dehn surgery coefficients

The elements of the type `Canon.PrimitiveSurgeryCoefficient` are those of the set
`Published2.DehnFilling.primitiveCoefficients`: the symbol `∞` and the pairs of coprime integers.

## Main definition

* `Published2.Links.DehnSurgery.primitiveCoefficientEquiv`: the correspondence.
-/

open Published2.DehnFilling
open scoped OnePoint

namespace Published2.Links.DehnSurgery

/-- **The primitive Dehn surgery coefficients are the same in the two forms**: the elements of
`Canon.PrimitiveSurgeryCoefficient` are those of the set
`Published2.DehnFilling.primitiveCoefficients`. The coefficient of an unfilled cusp is `∞` in both,
and a pair of coprime integers is the same pair in both. -/
def primitiveCoefficientEquiv : Canon.PrimitiveSurgeryCoefficient ≃ primitiveCoefficients where
  toFun
    | none => ⟨∞, Or.inl rfl⟩
    | some d => ⟨(d.1 : ℤ × ℤ), Or.inr ⟨_, _, d.2, rfl⟩⟩
  invFun
    | ⟨none, _⟩ => none
    | ⟨some d, h⟩ => some ⟨d, by
        obtain h | ⟨α, β, hαβ, h⟩ := h
        · exact absurd h (OnePoint.coe_ne_infty d)
        · rwa [OnePoint.coe_injective h]⟩
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv
    | ⟨none, _⟩ => rfl
    | ⟨some _, _⟩ => rfl

/-- The coefficient of an unfilled cusp is `∞` in both forms. -/
@[simp]
theorem coe_primitiveCoefficientEquiv_none :
    (primitiveCoefficientEquiv none : OnePoint (ℤ × ℤ)) = ∞ :=
  rfl

/-- A pair of coprime integers is the same pair in both forms. -/
@[simp]
theorem coe_primitiveCoefficientEquiv_some (d : {d : ℤ × ℤ // IsCoprime d.1 d.2}) :
    (primitiveCoefficientEquiv (some d) : OnePoint (ℤ × ℤ)) = (d : ℤ × ℤ) :=
  rfl

end Published2.Links.DehnSurgery
