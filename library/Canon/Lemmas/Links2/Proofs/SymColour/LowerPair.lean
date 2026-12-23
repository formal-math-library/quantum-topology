import Canon.Lemmas.Links2.Proofs.SymColour.QuantumInteger
import Canon.Lemmas.Links2.Proofs.SymColour.SymPower
import Canon.Lemmas.QuantumGroup.TorusTensor

/-!
# The lowering operators on pairs of monomials

The proofs on invariants coloured by symmetric powers let the generator `F_i` act on pairs of
monomials by `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, for all numbers of colours at once. This file proves that the
operator over `ℚ(q)` is the official operator of `F_i` on the tensor products of the integrable
modules `V(n₁ ω₁)` and `V(n₂ ω₁)` of the quantum group of type `A_m`, for all `m`, `n₁`, `n₂`. Every
pair of monomials lies in one of these tensor products, and for other parameters the operator is the
specialization of the one over `ℚ(q)`.

## Main results

* `Published2.Links.SymColour.pairMap`: the tensor product inside the combinations of pairs, with
  `pairMap_injective` and `range_pairMap`.
* `Published2.Links.SymColour.lowerPair_pairMap`: the two operators agree.
* `Published2.Links.SymColour.exists_lowerPair_eq_eval`: the other parameters.
-/

noncomputable section

open QuantumGroup hiding qInt qInt_zero
open Homfly.SymColour QuantumGroup.CartanDatum
open Finsupp (single)

namespace Published2.Links.SymColour

section Pairs

variable {P : Type*} [AddCommGroup P] {m : ℕ} (W : WeightLattice (typeA m) P) {lam : Fin 2 → P}
  (hlam : ∀ j, W.IsDominant (lam j)) {n : Fin 2 → ℕ}
  (hn : ∀ j i, W.coroot i (lam j) = if (i : ℕ) = 0 then (n j : ℤ) else 0)

open scoped TensorProduct

/-- The tensor product of two official modules of highest weights `n₁ ω₁` and `n₂ ω₁` inside the
combinations of pairs of monomials: the tensor product of two monomials goes to their pair. -/
def pairMap : (⨂[RatFunc ℚ] j, IntegrableModule W (lam j) (hlam j)) →ₗ[RatFunc ℚ]
    ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ RatFunc ℚ) :=
  (Basis.piTensorProduct fun j => monomialBasis W (hlam j) (hn j)).constr (RatFunc ℚ)
    fun p => single ((p 0).1, (p 1).1) 1

/-- The tensor product of two monomials goes to their pair. -/
theorem pairMap_tprod (p : ∀ j, Mono m (n j)) :
    pairMap W hlam hn
        (PiTensorProduct.tprod (RatFunc ℚ) fun j => monomialBasis W (hlam j) (hn j) (p j)) =
      single ((p 0).1, (p 1).1) 1 := by
  rw [← Basis.piTensorProduct_apply, pairMap, Module.Basis.constr_basis]

/-- The tensor product is embedded in the combinations of pairs of monomials. -/
theorem pairMap_injective : Function.Injective (pairMap W hlam hn) := by
  refine Module.Basis.injective_constr_of_linearIndependent _
    (Finsupp.basisSingleOne.linearIndependent.comp
      (fun p : ∀ j, Mono m (n j) => ((p 0).1, (p 1).1)) fun p p' h => ?_)
  funext j
  obtain ⟨h0, h1⟩ := Prod.mk.injEq .. ▸ h
  fin_cases j
  · exact Subtype.ext h0
  · exact Subtype.ext h1

/-- The image of the tensor product is spanned by the pairs of monomials of degrees `n₁` and `n₂` in
the colours `0, …, m`. -/
theorem range_pairMap : LinearMap.range (pairMap W hlam hn) =
    Finsupp.supported (RatFunc ℚ) (RatFunc ℚ)
      {p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) | p.1 ∈ (Finset.range (m + 1)).finsuppAntidiag (n 0) ∧
        p.2 ∈ (Finset.range (m + 1)).finsuppAntidiag (n 1)} := by
  rw [pairMap, Module.Basis.constr_range, Finsupp.supported_eq_span_single]
  congr 1
  ext f
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨(p 0).2, (p 1).2⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨Fin.cons ⟨a, ha⟩ (Fin.cons ⟨b, hb⟩ finZeroElim), rfl⟩

/-- The first summand of the coproduct of `F_i` on a pair of monomials. -/
theorem pairMap_tprod_F_K (i : Fin m) (p : ∀ j, Mono m (n j))
    {x : ∀ j, IntegrableModule W (lam j) (hlam j)}
    (h0 : x 0 = Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i •
      monomialBasis W (hlam 0) (hn 0) (p 0))
    (h1 : x 1 = Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-W.torusDatum.root i) •
      monomialBasis W (hlam 1) (hn 1) (p 1)) :
    pairMap W hlam hn (PiTensorProduct.tprod (RatFunc ℚ) x) =
      single (lowerMono i (p 0).1, (p 1).1) (qInt (genericParameter ℚ) ((p 0).1 (i : ℕ)) *
        ((genericParameter ℚ ^ (-rootDegree i (p 1).1) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
  by_cases h : (p 0).1 (i : ℕ) = 0
  · rw [F_smul_monomialBasis_eq_zero W (hlam 0) (hn 0) i h] at h0
    rw [MultilinearMap.map_coord_zero _ 0 h0, map_zero, h, Nat.cast_zero, qInt_zero, zero_mul,
      Finsupp.single_zero]
  · have hx : x = fun j => (![qInt (genericParameter ℚ) ((p 0).1 (i : ℕ)),
          ((genericParameter ℚ ^ (-rootDegree i (p 1).1) : (RatFunc ℚ)ˣ) : RatFunc ℚ)] :
            Fin 2 → RatFunc ℚ) j •
        monomialBasis W (hlam j) (hn j)
          (Function.update p 0 ⟨_, lowerMono_mem i.isLt (p 0) h⟩ j) := by
      funext j
      fin_cases j
      · exact h0.trans (F_smul_monomialBasis W (hlam 0) (hn 0) i h)
      · exact h1.trans (K_neg_smul_monomialBasis W (hlam 1) (hn 1) i (p 1))
    rw [hx, MultilinearMap.map_smul_univ, map_smul, pairMap_tprod, Fin.prod_univ_two,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

/-- The second summand of the coproduct of `F_i` on a pair of monomials. -/
theorem pairMap_tprod_F (i : Fin m) (p : ∀ j, Mono m (n j))
    {x : ∀ j, IntegrableModule W (lam j) (hlam j)}
    (h0 : x 0 = monomialBasis W (hlam 0) (hn 0) (p 0))
    (h1 : x 1 = Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i •
      monomialBasis W (hlam 1) (hn 1) (p 1)) :
    pairMap W hlam hn (PiTensorProduct.tprod (RatFunc ℚ) x) =
      single ((p 0).1, lowerMono i (p 1).1) (qInt (genericParameter ℚ) ((p 1).1 (i : ℕ))) := by
  by_cases h : (p 1).1 (i : ℕ) = 0
  · rw [F_smul_monomialBasis_eq_zero W (hlam 1) (hn 1) i h] at h1
    rw [MultilinearMap.map_coord_zero _ 1 h1, map_zero, h, Nat.cast_zero, qInt_zero,
      Finsupp.single_zero]
  · have hx : x = fun j => (![1, qInt (genericParameter ℚ) ((p 1).1 (i : ℕ))] :
            Fin 2 → RatFunc ℚ) j •
        monomialBasis W (hlam j) (hn j)
          (Function.update p 1 ⟨_, lowerMono_mem i.isLt (p 1) h⟩ j) := by
      funext j
      fin_cases j
      · exact h0.trans (one_smul _ _).symm
      · exact h1.trans (F_smul_monomialBasis W (hlam 1) (hn 1) i h)
    rw [hx, MultilinearMap.map_smul_univ, map_smul, pairMap_tprod, Fin.prod_univ_two,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg (single _) (one_mul _)

/-- The generator `F_i` on pairs of monomials in the proofs is the official one: on the tensor
product of the integrable modules of highest weights `n₁ ω₁` and `n₂ ω₁` of the quantum group of
type `A_m` over `ℚ(q)`, for every `i < m` and every weight lattice. -/
theorem lowerPair_pairMap (i : Fin m)
    (t : ⨂[RatFunc ℚ] j, IntegrableModule W (lam j) (hlam j)) :
    lowerPair (genericParameter ℚ) i (pairMap W hlam hn t) =
      pairMap W hlam hn (IntegrableModule.piTensorF W lam hlam i t) := by
  suffices h : lowerPair (genericParameter ℚ) i ∘ₗ pairMap W hlam hn =
      pairMap W hlam hn ∘ₗ IntegrableModule.piTensorF W lam hlam i from LinearMap.congr_fun h t
  refine (Basis.piTensorProduct fun j => monomialBasis W (hlam j) (hn j)).ext fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Basis.piTensorProduct_apply, pairMap_tprod,
    IntegrableModule.piTensorF_eq_sum_lsmul, LinearMap.sum_apply, Fin.sum_univ_two,
    PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, map_add,
    pairMap_tprod_F_K W hlam hn i p rfl rfl, pairMap_tprod_F W hlam hn i p (one_smul _ _) rfl,
    lowerPair, Finsupp.linearCombination_single, one_smul]

end Pairs

/-- The entries of the generator `F_i` on pairs of monomials are Laurent polynomials in the
parameter: for every field and every parameter `v` other than `1` and `-1`, the operator of the
proofs is the specialization at `q = v` of the operator at the indeterminate `q`. -/
theorem exists_lowerPair_eq_eval (i : ℕ) (p r : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :
    ∃ c : LaurentPolynomial ℤ, ∀ {K : Type*} [Field K] (v : Kˣ), (v : K) - (v : K)⁻¹ ≠ 0 →
      lowerPair v i (single p 1) r = c.eval₂ (Int.castRingHom K) v := by
  classical
  let T : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  refine ⟨(if (lowerMono i p.1, p.2) = r then
      QuantumGroup.qInt T (p.1 i) * LaurentPolynomial.T (-rootDegree i p.2) else 0) +
    if (p.1, lowerMono i p.2) = r then QuantumGroup.qInt T (p.2 i) else 0, fun {K} _ v hv => ?_⟩
  have hT : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom K) v :
      LaurentPolynomial ℤ →* K) T = v := Units.ext <| by
    show LaurentPolynomial.eval₂ (Int.castRingHom K) v (LaurentPolynomial.T 1) = v
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have hq (a : ℤ) : LaurentPolynomial.eval₂ (Int.castRingHom K) v (QuantumGroup.qInt T a) =
      qInt v a := by
    rw [QuantumGroup.map_qInt, hT, qInt_eq_qInt hv]
  rw [lowerPair, Finsupp.linearCombination_single, one_smul, Finsupp.add_apply,
    Finsupp.single_apply, Finsupp.single_apply, map_add]
  congr 1
  · split_ifs
    · rw [map_mul, hq, LaurentPolynomial.eval₂_T]
    · rw [map_zero]
  · split_ifs
    · rw [hq]
    · rw [map_zero]

end Published2.Links.SymColour
