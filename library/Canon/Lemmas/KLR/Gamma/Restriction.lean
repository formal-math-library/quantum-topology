/-
The homomorphism `γ` of Khovanov and Lauda converts Lusztig's comultiplication into `[Res]`.
-/
import Canon.Lemmas.KLR.Gamma.Comul
import Canon.Lemmas.KLR.Gamma.ComulWord
import Canon.Lemmas.KLR.Gamma.Free
import Canon.Lemmas.KLR.Gamma.IntegralForm
import Canon.Lemmas.QuantumGroup.LusztigIntegralWords

/-!
# The homomorphism `γ` and the comultiplications

For a graph `G` and a field `k`, a comultiplication `[Res]` of the Grothendieck ring
`K₀(R) = ⨁_ν K₀(R(ν))` is given on the class of a sequence `i₁ ⋯ iₘ` by the formula for
Lusztig's `r` on the monomial `θ_{i₁} ⋯ θ_{iₘ}`, and every element of Lusztig's algebra `f` has a
nonzero multiple in the span of the monomials over `ℤ[q, q⁻¹]`; as `K₀(R) ⊗ K₀(R)` has no
torsion, a homomorphism `γ` from the integral form `A_f` to `K₀(R)` with the property
`KLRAlgebra.IsGamma` converts `r` into `[Res]`.

## Main results

* `KLRAlgebra.IsGamma.comul_eq`: `[Res] ∘ γ = (γ ⊗ γ) ∘ r`.
* `KLRAlgebra.IsGamma.comulInt_eq`: `γ` converts a comultiplication of `A_f` that induces `r`
  into `[Res]`.
-/

universe u v

open scoped TensorProduct DirectSum

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} [DecidableEq I] {G : SimpleGraph I} {k : Type v} [Field k]

/-- **`γ` converts `r` into `[Res]`.** For `x` in `A_f`, Lusztig's `r (x)` is a sum of tensors
`y ⊗ z` of elements of `A_f`, and for every such expression of `r (x)` the comultiplication
`[Res] (γ x)` is the sum of the tensors `γ y ⊗ γ z`. -/
theorem IsGamma.comul_eq {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[LaurentPolynomial ℤ]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[LaurentPolynomial ℤ]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (hΔ : K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ)
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G)) :
    (∃ l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
        LusztigAlgebraB.integralForm (graphCartanDatum G)),
      LusztigAlgebraB.comul (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) =
        (l.map fun p => (p.1 : LusztigAlgebraB (graphCartanDatum G)) ⊗ₜ[RatFunc ℚ]
          (p.2 : LusztigAlgebraB (graphCartanDatum G))).sum) ∧
    ∀ l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
        LusztigAlgebraB.integralForm (graphCartanDatum G)),
      LusztigAlgebraB.comul (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) =
        (l.map fun p => (p.1 : LusztigAlgebraB (graphCartanDatum G)) ⊗ₜ[RatFunc ℚ]
          (p.2 : LusztigAlgebraB (graphCartanDatum G))).sum →
      Δ (γ x) = (l.map fun p => γ p.1 ⊗ₜ[LaurentPolynomial ℤ] γ p.2).sum := by
  refine ⟨?_, fun l hl => ?_⟩
  · obtain ⟨l, -, hl⟩ :=
      LusztigAlgebraB.exists_comul_eq_sum_of_mem_integralForm (graphCartanDatum G) x.2
    exact ⟨l, hl⟩
  · exact hγ.comul_eq_of_map_divClass_simpleWord (K0.free_graph G k)
      (fun i => K0.IsComul.map_divClass_simpleWord G k hΔ i) x l hl

/-- **`γ` is compatible with the comultiplications of `A_f` and `K₀(R)`.** If `Δ'` is a
comultiplication of `A_f` inducing Lusztig's `r`, then for every expression of `Δ' x` as a sum of
tensors `y ⊗ z` the comultiplication `[Res] (γ x)` is the sum of the tensors `γ y ⊗ γ z`. -/
theorem IsGamma.comulInt_eq {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[LaurentPolynomial ℤ]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[LaurentPolynomial ℤ]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (hΔ : K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ)
    {Δ' : LusztigAlgebraB.integralForm (graphCartanDatum G) →ₗ[laurentSubalgebra ℤ ℚ]
      LusztigAlgebraB.integralForm (graphCartanDatum G) ⊗[laurentSubalgebra ℤ ℚ]
        LusztigAlgebraB.integralForm (graphCartanDatum G)}
    (hΔ' : IsComulInt G Δ') (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
      LusztigAlgebraB.integralForm (graphCartanDatum G)))
    (hl : Δ' x = (l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum) :
    Δ (γ x) = (l.map fun p => γ p.1 ⊗ₜ[LaurentPolynomial ℤ] γ p.2).sum := by
  obtain ⟨l₀, h₀, h₀'⟩ := hΔ' x
  refine (hγ.comul_eq hΔ x).2 l ?_
  rw [h₀', ← Subalgebra.tensorVal_list_sum, ← Subalgebra.tensorVal_list_sum, ← h₀, hl]

end KLRAlgebra
