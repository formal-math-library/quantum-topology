/-
The data of the ribbon element of Snyder and Tingley for `sl₃`.
-/
import Canon.KLR.CupCap
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.QuantumGroup.LusztigRepBraiding
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The data of the ribbon element of Snyder and Tingley for `sl₃`

For `sl₃` and the word `s₀ s₁ s₀` of the longest element the number `2ρ^∨(μ)` is
`2 (μ₀ + μ₁)`, so the sign of the ribbon element is trivial.

## Main results

* `FurtherTheory.Webster.twoRhoCheck_typeA2`: the value of `2ρ^∨`.
* `FurtherTheory.Webster.exists_ribbonDatum_typeA2`: data whose root of `q` is the variable.
-/

open KLR.CupCap QuantumGroup

open scoped LaurentPolynomial

namespace FurtherTheory.Webster

/-- For `sl₃` the number `2ρ^∨(μ)` read off the word `s₀ s₁ s₀` is `2 (μ₀ + μ₁)`. -/
theorem twoRhoCheck_typeA2 (μ : Fin 2 → ℕ) :
    twoRhoCheck (CartanDatum.typeA 2) [0, 1, 0] μ = 2 * (μ 0 + μ 1) := by
  have h00 : (CartanDatum.typeA 2).cartan 0 0 = 2 := by decide
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  simp only [twoRhoCheck, extremalSequence, CartanDatum.simpleReflection, CartanDatum.simpleRoot,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, h00, h01, h10]
  omega

/-- For `sl₃` there are data of a ribbon structure whose root of `q` is the variable, whose form is
that of the root system and whose sign on `μ` is `(-1) ^ 2ρ^∨(μ)`. -/
theorem exists_ribbonDatum_typeA2 (hC : (CartanDatum.typeA 2).IsFiniteType)
    (hN : (CartanDatum.typeA 2).IsNormalized) :
    ∃ (q : ℤ[T;T⁻¹]ˣ) (R : RibbonDatum (ReductiveDatum.simplyConnected (CartanDatum.typeA 2) hC hN)
        ℤ[T;T⁻¹] q), R.denom = (CartanDatum.typeA 2).index ∧
      (∀ x y : Fin 2 → ℤ, R.form x y = (CartanDatum.typeA 2).scaledWeightForm x y) ∧
      (R.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ∧
      ∀ μ : Fin 2 → ℕ, R.parity (fun i => (μ i : ℤ)) =
        (twoRhoCheck (CartanDatum.typeA 2) [0, 1, 0] μ : ZMod 2) := by
  let C := CartanDatum.typeA 2
  let t : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  refine ⟨t ^ C.index,
    { denom := C.index
      denom_ne_zero := C.index_ne_zero hC
      form := AddMonoidHom.mk'
        (fun x => AddMonoidHom.mk' (C.scaledWeightForm x) (C.scaledWeightForm_add_right x))
        fun x x' => AddMonoidHom.ext (C.scaledWeightForm_add_left x x')
      form_symm := fun x y => C.scaledWeightForm_comm x y
      form_root := fun x i => C.scaledWeightForm_simpleRoot_right i x
      qRoot := t
      qRoot_zpow := rfl
      parity := 0
      parity_root := fun _ => rfl }, rfl, fun _ _ => rfl, IsUnit.unit_spec _, fun μ => ?_⟩
  rw [twoRhoCheck_typeA2, Nat.cast_mul]
  exact (zero_mul _).symm

end FurtherTheory.Webster
