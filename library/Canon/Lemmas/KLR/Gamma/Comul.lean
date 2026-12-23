import Canon.Lemmas.KLR.Gamma.Semilinear
import Canon.Lemmas.QuantumGroup.LusztigIntegral.ComulSemilinear
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The homomorphism `γ` and the comultiplications

The homomorphism `γ : A_f → K₀(R)` of Khovanov and Lauda carries Lusztig's comultiplication `r`
to the comultiplication `[Res]` of `K₀(R)`: if `r (x) = ∑ y ⊗ z` in `f ⊗ f` with `y`, `z` in the
integral form `A_f`, then `[Res] (γ x) = ∑ γ y ⊗ γ z`.  This file reduces the statement to two
facts, which are its hypotheses here:

* the groups `K₀(R(ν))` are free over `ℤ[T; T⁻¹]`;
* `[Res]` of the class of a sequence `i₁ ⋯ iₘ` is `∑_s T ^ (-e_s) [P_{i|s}] ⊗ [P_{i|sᶜ}]`, the
  sum over the markings `s` of the positions, which is the formula for `r` on the monomial
  `θ_{i₁} ⋯ θ_{iₘ}`.

## Main results

* `KLRAlgebra.coe_integralWord_eq_prod_dividedPower`: a monomial `θ_w` is the product of the
  first divided powers of its letters, so that `γ` sends it to the class of the sequence `w`.
* `KLRAlgebra.IsGamma.comul_eq_of_map_divClass_simpleWord`: the reduction.
-/

universe u v

open scoped TensorProduct DirectSum

namespace KLRAlgebra

open QuantumGroup

/-- The monomial `θ_w` of a word is the product of the first divided powers of its letters. -/
theorem coe_integralWord_eq_prod_dividedPower {I : Type u} (C : CartanDatum I)
    (v : (RatFunc ℚ)ˣ) (w : List I) :
    (LusztigAlgebraB.integralWord C w : LusztigAlgebraB C) =
      ((simpleWord w).map fun p => dividedPowerB v (LusztigAlgebraB.theta C p.1) p.2).prod := by
  rw [LusztigAlgebraB.coe_integralWord]
  induction w with
  | nil => rw [LusztigFree.word_nil, map_one, simpleWord, List.map_nil, List.map_nil, List.prod_nil]
  | cons j w ih =>
    rw [LusztigFree.word_cons, map_mul, LusztigAlgebraB.mk_ι, ih]
    show _ = (((j, 1) :: simpleWord w).map fun p =>
      dividedPowerB v (LusztigAlgebraB.theta C p.1) p.2).prod
    rw [List.map_cons, List.prod_cons, dividedPower_one]

variable {I : Type u} [DecidableEq I] {G : SimpleGraph I} {k : Type v} [Field k]

/-- The homomorphism `γ` sends the monomial `θ_w` to the class of the sequence `w`. -/
theorem IsGamma.apply_integralWord
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) (w : List I) :
    γ (LusztigAlgebraB.integralWord (graphCartanDatum G) w) =
      K0.divClass (graphForm G) (graphDatum G) (simpleWord w) :=
  hγ.2 (simpleWord w) _ (coe_integralWord_eq_prod_dividedPower _ _ w)

/-- **`γ` carries `r` to `[Res]`**, given that the groups `K₀(R(ν))` are free and that `Δ` is
given on the classes of the sequences `i₁ ⋯ iₘ` by the formula for Lusztig's `r` on the
monomials: if `r (x) = ∑ y ⊗ z` in `f ⊗ f` for a list of pairs `(y, z)` of elements of `A_f`,
then `Δ (γ x) = ∑ γ y ⊗ γ z`. -/
theorem IsGamma.comul_eq_of_map_divClass_simpleWord
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (hfree : ∀ ν : Multiset I, Module.Free (LaurentPolynomial ℤ)
      (K₀ (graphForm G) (graphDatum (k := k) G) ν))
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[LaurentPolynomial ℤ]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[LaurentPolynomial ℤ]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (hΔ : ∀ {m : ℕ} (i : Fin m → I),
      Δ (K0.divClass (graphForm G) (graphDatum G) (simpleWord (List.ofFn i))) =
        ∑ s : Fin m → Bool,
          (LaurentPolynomial.T (-LusztigFree.splitPairing (graphCartanDatum G) i s) :
              LaurentPolynomial ℤ) •
            (K0.divClass (graphForm G) (graphDatum G)
                (simpleWord (LusztigFree.subword i s true)) ⊗ₜ[LaurentPolynomial ℤ]
              K0.divClass (graphForm G) (graphDatum G)
                (simpleWord (LusztigFree.subword i s false))))
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
      LusztigAlgebraB.integralForm (graphCartanDatum G)))
    (hl : LusztigAlgebraB.comul (graphCartanDatum G)
        (x : LusztigAlgebraB (graphCartanDatum G)) =
      (l.map fun p => (p.1 : LusztigAlgebraB (graphCartanDatum G)) ⊗ₜ[RatFunc ℚ]
        (p.2 : LusztigAlgebraB (graphCartanDatum G))).sum) :
    Δ (γ x) = (l.map fun p => γ p.1 ⊗ₜ[LaurentPolynomial ℤ] γ p.2).sum := by
  refine LusztigAlgebraB.comul_eq_of_forall_integralWord (graphCartanDatum G)
    (laurentEquiv.symm : laurentSubalgebra ℤ ℚ →+* LaurentPolynomial ℤ)
    laurentEquiv.symm.injective (fun r t hr h => (smul_eq_zero_iff_right hr).1 h)
    (γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) (hγ.map_smul G k) Δ (fun i => ?_) x l hl
  show Δ (γ _) = _
  rw [hγ.apply_integralWord, hΔ i]
  refine Finset.sum_congr rfl fun s _ => ?_
  show _ = laurentEquiv.symm _ • (γ _ ⊗ₜ[LaurentPolynomial ℤ] γ _)
  rw [hγ.apply_integralWord, hγ.apply_integralWord, laurentEquiv_symm_eq_T _ _ rfl]

end KLRAlgebra
