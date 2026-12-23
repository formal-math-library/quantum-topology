/-
The Grothendieck ring `K₀(R)` of the algebras `R(ν)` of a graph is a twisted bialgebra.
-/
import Canon.Lemmas.Algebra.TwistedBialgebraEquiv
import Canon.Lemmas.KLR.DivClassSpan
import Canon.Lemmas.KLR.Gamma.Exists
import Canon.Lemmas.KLR.Gamma.Injective
import Canon.Lemmas.KLR.Gamma.IntegralBialgebra
import Canon.Lemmas.KLR.Gamma.Restriction
import Canon.Lemmas.KLR.Gamma.Unique
import Canon.Lemmas.KLR.LaurentUnit
import Canon.Lemmas.KLR.WeightGrading

/-!
# The twisted bialgebra `K₀(R)`

Let `γ` be a ring homomorphism from Lusztig's integral form `A_f` of the algebra `f` of a graph
to the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` with the property `KLRAlgebra.IsGamma`. The
classes of the divided power sequences span `K₀(R)` over `ℤ[q, q⁻¹]`, so `γ` is surjective; it is
injective, takes the weight space of `ν` to `K₀(R(ν))` and converts the comultiplication of `A_f`
into `[Res]`. The structure of a twisted bialgebra on `A_f`, which comes from that of `f`, is
therefore carried to `K₀(R)` along `γ`.

## Main results

* `KLRAlgebra.IsGamma.surjective`: `γ` is surjective.
* `KLRAlgebra.K0.exists_gradedAlgebra_isTwistedBialgebra`: the summands `K₀(R(ν))` make `K₀(R)` a
  graded algebra over `ℤ[q, q⁻¹]`, and with `[Res]` a twisted bialgebra for the form of the graph.
-/

universe u v

open scoped TensorProduct DirectSum

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

/-- The homomorphism `γ` from Lusztig's integral form `A_f` to the Grothendieck ring `K₀(R)` is
surjective, because the classes of the divided power sequences span `K₀(R)`. -/
theorem IsGamma.surjective {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
    ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) :
    Function.Surjective γ :=
  hγ.surjective_of_span G k (K0.span_divClass_graph G k)

/-- **`K₀(R)` is a twisted bialgebra.** The summands `K₀(R(ν))` make the Grothendieck ring
`K₀(R)` of a graph a graded algebra over `ℤ[q, q⁻¹]`, and with the comultiplication `[Res]` it is
a twisted bialgebra for the bilinear form of the graph and the parameter `q`. -/
theorem K0.exists_gradedAlgebra_isTwistedBialgebra
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[LaurentPolynomial ℤ]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[LaurentPolynomial ℤ]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (hΔ : K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ) :
    ∃ _ : GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof
        (LaurentPolynomial ℤ) (Multiset I)
        (fun ν => K₀ (graphForm G) (graphDatum (k := k) G) ν) (Finsupp.toMultiset ν)),
      IsTwistedBialgebra (LaurentPolynomial.isUnit_T 1).unit
        (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
          (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (graphForm G i j)))
        (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I)
          (fun ν => K₀ (graphForm G) (graphDatum (k := k) G) ν) (Finsupp.toMultiset ν))) Δ := by
  obtain ⟨qS, hq⟩ := exists_unit_laurentSubalgebra_eq_X
  obtain ⟨Δ', hΔ'⟩ := exists_isComulInt G
  obtain ⟨γ, hγ⟩ := exists_isGamma G k
  obtain ⟨inst, h8⟩ := exists_gradedAlgebra_isTwistedBialgebra_integralForm G hq hΔ'
  refine ⟨K0.gradedAlgebra (graphForm G) (graphDatum (k := k) G), ?_⟩
  let := K0.gradedAlgebra (graphForm G) (graphDatum (k := k) G)
  refine IsTwistedBialgebra.of_bijective
    (τ := (laurentEquiv.symm : laurentSubalgebra ℤ ℚ →+* LaurentPolynomial ℤ)) (ψ := γ)
    laurentEquiv.symm.bijective ?_ _ ⟨hγ.injective G k, hγ.surjective G k⟩
    (fun r x => hγ.map_smul G k r x) (fun ν x hx => hγ.map_weightSpace G k ν x hx)
    (fun x l hl => hγ.comulInt_eq hΔ hΔ' x l hl) h8
  exact laurentEquiv_symm_eq_T 1 _ (hq.trans (zpow_one _).symm)

end KLRAlgebra
