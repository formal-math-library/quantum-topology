/-
Letters of braid words on tensor powers of quantum symmetric powers.
-/
import Canon.Lemmas.Links2.Proofs.SymColour.Braiding
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Letters of braid words on tensor powers

The proofs on the HOMFLY polynomial coloured by symmetric powers let a letter of a braid word on `k`
strands act on the states of monomials of its strands (`Homfly.SymColour.symSite`).  On the tensor
power of the `n`-th quantum symmetric power of the vector representation this is the official
operator `TensorPower.adjacentOperator` of the braiding or its inverse on two neighbouring factors.

## Main definitions and results

* `Published2.Links.SymColour.stateMap`: the tensor power inside the combinations of states, with
  `stateMap_injective`.
* `Published2.Links.SymColour.symSite_stateMap`: the two operators agree.
-/

noncomputable section

open Finsupp (single)
open QuantumGroup QuantumInvariant QuantumGroup.CartanDatum
open Homfly.SymColour hiding qInt qInt_zero
open Published2.QuantumSymmetricPower
open scoped Matrix TensorProduct

namespace Published2.Links.SymColour

variable {K : Type*} [Field K] {m n k : ℕ} {s : Kˣ}

variable (K m n) in
/-- The `n`-th quantum symmetric power in `m + 1` variables. -/
abbrev Power : Type _ := Finset.finAntidiagonal (m + 1) n →₀ K

variable (K m n) in
/-- The basis of pairs of monomials of the tensor square. -/
abbrev pairBasis : Module.Basis (Mono m n × Mono m n) K (Power K m n ⊗[K] Power K m n) :=
  (SymmetricPower.monoBasis m n K).tensorProduct (SymmetricPower.monoBasis m n K)

variable (K m n k) in
/-- The tensor power inside the combinations of states of monomials. -/
def stateMap : (⨂[K]^k (Power K m n)) →ₗ[K] ((Fin k → ℕ →₀ ℕ) →₀ K) :=
  (Basis.piTensorProduct fun _ : Fin k => SymmetricPower.monoBasis m n K).constr K
    fun f => single (stateVal f) 1

/-- The tensor product of monomials goes to their state. -/
theorem stateMap_tprod (f : Fin k → Mono m n) :
    stateMap K m n k (PiTensorProduct.tprod K fun j => SymmetricPower.monoBasis m n K (f j)) =
      single (stateVal f) 1 := by
  rw [← Basis.piTensorProduct_apply, stateMap, Module.Basis.constr_basis]

/-- The tensor power is embedded in the combinations of states. -/
theorem stateMap_injective : Function.Injective (stateMap K m n k) :=
  Module.Basis.injective_constr_of_linearIndependent _
    (Finsupp.basisSingleOne.linearIndependent.comp _ stateVal_injective)

/-- A matrix on pairs of monomials, put into two neighbouring places of a tensor power. -/
theorem stateMap_adjacentOperator (M : Matrix (Mono m n × Mono m n) (Mono m n × Mono m n) K)
    (l : Fin (k - 1) × Bool) (f : Fin k → Mono m n) :
    stateMap K m n k (TensorPower.adjacentOperator K (Power K m n) k l.1
        (Matrix.toLin (pairBasis K m n) (pairBasis K m n) M)
        (PiTensorProduct.tprod K fun j => SymmetricPower.monoBasis m n K (f j))) =
      Finsupp.mapDomain (fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) =>
          Function.update (Function.update (stateVal f) (siteLeft l) p.1) (siteRight l) p.2)
        (∑ r, single (r.1.1, r.2.1) (M r (f (siteLeft l), f (siteRight l)))) := by
  have hLR : siteLeft l ≠ siteRight l := fun h => by
    have := congrArg Fin.val h
    simp [siteLeft, siteRight] at this
  rw [TensorPower.adjacentOperator_tprod l.1 hLR rfl rfl, ← Module.Basis.tensorProduct_apply,
    Matrix.toLin_self, map_sum, map_sum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, map_smul, Module.Basis.tensorProduct_apply, TensorPower.insertTwo_tmul,
    Finsupp.mapDomain_single]
  have h : (Function.update (Function.update
        (fun j => SymmetricPower.monoBasis m n K (f j)) (siteLeft l)
          (SymmetricPower.monoBasis m n K r.1)) (siteRight l)
          (SymmetricPower.monoBasis m n K r.2)) = fun j => SymmetricPower.monoBasis m n K
            (Function.update (Function.update f (siteLeft l) r.1) (siteRight l) r.2 j) := by
    funext j
    simp only [Function.update_apply]
    split_ifs <;> rfl
  rw [h, stateMap_tprod, Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1
  funext j
  simp only [stateVal, Function.update_apply]
  split_ifs <;> rfl

variable (hs : ¬ IsOfFinOrder s) {w₀ : List (Fin m)} (hw₀ : (typeA m).IsLongestWord w₀)

/-- The braiding of the `n`-th quantum symmetric power with itself in the normalisation of the
proofs, as a matrix on pairs of monomials. -/
abbrev letterMatrix (n : ℕ) (w₀ : List (Fin m)) :
    Matrix (Mono m n × Mono m n) (Mono m n × Mono m n) K :=
  ((s ^ ((n : ℤ) * n) : Kˣ) : K) •
    braiding (typeA m) s (powerMatrix m n hs) (powerMatrix m n hs) w₀

include hw₀

/-- The braiding of two monomials of the same degree. -/
theorem symBraid_eq_sum_letterMatrix (a b : Mono m n) :
    symBraid (s ^ (typeA m).index) a.1 b.1 =
      ∑ r : Mono m n × Mono m n, single (r.1.1, r.2.1) (letterMatrix hs n w₀ r (a, b)) := by
  rw [symBraid_eq_sum hs hw₀, Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ => Finsupp.smul_single ..

/-- The inverse braiding of two monomials of the same degree. -/
theorem symBraidInv_eq_sum_letterMatrix (b a : Mono m n) :
    symBraidInv (s ^ (typeA m).index) b.1 a.1 =
      ∑ r : Mono m n × Mono m n, single (r.1.1, r.2.1) ((letterMatrix hs n w₀)⁻¹ r (b, a)) := by
  have h := braiding_mul_symBraidInv hs hw₀ (n := n) (n' := n)
  have h' : letterMatrix hs n w₀ * Matrix.of (fun r c : Mono m n × Mono m n =>
      symBraidInv (s ^ (typeA m).index) c.1.1 c.2.1 (r.1.1, r.2.1)) = 1 := by
    rw [← h, Matrix.smul_mul, ← Matrix.mul_smul]
    rfl
  rw [Matrix.inv_eq_right_inv h']
  exact eq_sum_of_mem_pairs (symBraidInv_mem_pairs b a)

/-- **Letters of braid words.**  For every number of strands a letter of a braid word acts on the
states of monomials of degree `n` in the colours `0, …, m` as the official operator of the braiding
on the two factors at its crossing, and an inverse letter as the operator of the inverse braiding.
The parameter is `s ^ D`, where `s` is no root of unity. -/
theorem symSite_stateMap (l : Fin (k - 1) × Bool) (x : ⨂[K]^k (Power K m n)) :
    symSite (s ^ (typeA m).index) l (stateMap K m n k x) =
      stateMap K m n k (TensorPower.adjacentOperator K (Power K m n) k l.1
        (Matrix.toLin (pairBasis K m n) (pairBasis K m n)
          (if l.2 then letterMatrix hs n w₀ else (letterMatrix hs n w₀)⁻¹)) x) := by
  generalize hM : (if l.2 then letterMatrix hs n w₀ else (letterMatrix hs n w₀)⁻¹) = M
  have key : symSite (s ^ (typeA m).index) l ∘ₗ stateMap K m n k =
      stateMap K m n k ∘ₗ TensorPower.adjacentOperator K (Power K m n) k l.1
        (Matrix.toLin (pairBasis K m n) (pairBasis K m n) M) := by
    refine (Basis.piTensorProduct fun _ : Fin k => SymmetricPower.monoBasis m n K).ext fun f => ?_
    rw [Basis.piTensorProduct_apply, LinearMap.comp_apply, LinearMap.comp_apply, stateMap_tprod,
      stateMap_adjacentOperator, symSite, Finsupp.linearCombination_single, one_smul, ← hM]
    congr 1
    cases l.2
    · exact symBraidInv_eq_sum_letterMatrix hs hw₀ _ _
    · exact symBraid_eq_sum_letterMatrix hs hw₀ _ _
  exact LinearMap.congr_fun key x

end Published2.Links.SymColour
