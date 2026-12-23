import Canon.KLR.CategorificationHom
import Canon.KLR.GrothendieckRing
import Canon.KLR.GraphCartanDatum
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.QuantumGroup.LusztigComul
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra

/-!
# The homomorphism `γ` of Khovanov and Lauda: the properties that determine it

For a graph `G` on `I` and a field `k`, the homomorphism `γ` from Lusztig's integral form `A_f`
to the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the algebras `R(ν)` of the graph is
determined by two properties: it is linear over `ℤ[q, q⁻¹]` and it sends every product of
divided powers to the class of the sequence; these are the property `KLRAlgebra.IsGamma G k γ`
of `Canon.KLR.CategorificationHom`. This file names the property of a comultiplication of
`A_f` and the identification of the two rings of Laurent polynomials in play: `ℤ[T; T⁻¹]`, which
acts on `K₀(R)`, and the subring `ℤ[q, q⁻¹]` of `ℚ(q)`, which acts on `A_f`.

## Main definitions

* `KLRAlgebra.laurentEquiv`: the isomorphism `ℤ[T; T⁻¹] ≃ ℤ[q, q⁻¹]`, `T ↦ q`.
* `KLRAlgebra.IsComulInt G Δ'`: `Δ'` is a comultiplication of `A_f` inducing Lusztig's `r`.
* `KLRAlgebra.simpleWord w`: a word as a divided power sequence with all powers `1`.
-/

universe u v

open scoped TensorProduct DirectSum

namespace KLRAlgebra

open QuantumGroup

/-- The ring `ℤ[T; T⁻¹]` of Laurent polynomials is the subring `ℤ[q, q⁻¹]` of `ℚ(q)`, with `T`
going to the variable `q`. -/
noncomputable def laurentEquiv : LaurentPolynomial ℤ ≃+* laurentSubalgebra ℤ ℚ :=
  (laurentEquivAdjoin (genericParameter ℚ) transcendental_int_ratFunc_X).toRingEquiv

/-- The isomorphism `laurentEquiv` is evaluation at `q`. -/
theorem coe_laurentEquiv (f : LaurentPolynomial ℤ) :
    ((laurentEquiv f : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      laurentAEval (genericParameter ℚ) f :=
  rfl

/-- The isomorphism `laurentEquiv` sends `T ^ n` to `q ^ n`. -/
theorem coe_laurentEquiv_T (n : ℤ) :
    ((laurentEquiv (LaurentPolynomial.T n) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      (RatFunc.X : RatFunc ℚ) ^ n := by
  rw [coe_laurentEquiv, laurentAEval_T, Units.val_zpow_eq_zpow_val]
  rfl

/-- A word `i₁ ⋯ i_m` as a divided power sequence with all powers `1`. -/
def simpleWord {I : Type u} (w : List I) : List (I × ℕ) :=
  w.map fun i => (i, 1)

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

omit [DecidableEq I] in
/-- The linear map `Δ'` from `A_f` to its tensor square over `ℤ[q, q⁻¹]` is a comultiplication
of `A_f` inducing Lusztig's map `r`: every value `Δ' x` is a sum of tensors `y ⊗ z` for which
`r (x)` is the sum of the tensors `y ⊗ z` in `f ⊗ f`. -/
def IsComulInt (Δ' : LusztigAlgebraB.integralForm (graphCartanDatum G) →ₗ[laurentSubalgebra ℤ ℚ]
    LusztigAlgebraB.integralForm (graphCartanDatum G) ⊗[laurentSubalgebra ℤ ℚ]
      LusztigAlgebraB.integralForm (graphCartanDatum G)) : Prop :=
  ∀ x : LusztigAlgebraB.integralForm (graphCartanDatum G),
    ∃ l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
        LusztigAlgebraB.integralForm (graphCartanDatum G)),
      Δ' x = (l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum ∧
      LusztigAlgebraB.comul (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) =
        (l.map fun p => (p.1 : LusztigAlgebraB (graphCartanDatum G)) ⊗ₜ[RatFunc ℚ]
          (p.2 : LusztigAlgebraB (graphCartanDatum G))).sum

end KLRAlgebra
