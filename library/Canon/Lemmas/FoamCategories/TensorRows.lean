/-
The factorization of a web as a tensor product.
-/
import Canon.FoamCategories.MarkedWeb
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The factorization of a web is a tensor product

Each row of a web has a factorization `R → R → R` with its two entries as maps, over the polynomial
ring `R` of all segments.  The factorization of the web is the tensor product of these.

## Main results

* `FoamCat.MarkedWeb.exists_equiv_tensor_rows`
-/

open MvPolynomial
open scoped TensorProduct

namespace FoamCat.MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (k : Type) [CommRing k]

/-- The members of a set, as a function with values `0` and `1`. -/
def finsetEquiv (m : ℕ) : (Fin m → Fin 2) ≃ Finset (Fin m) where
  toFun p := Finset.univ.filter fun r => p r = 1
  invFun S r := if r ∈ S then 1 else 0
  left_inv p := funext fun r => by
    by_cases h : p r = 1
    · simp [h]
    · simp [show p r = 0 by omega]
  right_inv S := by ext; simp

theorem finsetEquiv_update {m : ℕ} (p : Fin m → Fin 2) (r : Fin m) :
    finsetEquiv m (Function.update p r (p r + 1)) = symmDiff (finsetEquiv m p) {r} := by
  ext s
  rcases eq_or_ne s r with rfl | h
  · have : p s + 1 = 1 ↔ ¬p s = 1 := by omega
    simp [finsetEquiv, Finset.mem_symmDiff, this]
  · simp [finsetEquiv, Finset.mem_symmDiff, h]

theorem card_filter_finsetEquiv {m : ℕ} (p : Fin m → Fin 2) (r : Fin m) :
    ((finsetEquiv m p).filter (· < r)).card = ∑ s with s < r, (p s : ℕ) := by
  rw [finsetEquiv, Equiv.coe_fn_mk, Finset.filter_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : p s = 1
  · simp [h]
  · simp [show p s = 0 by omega]

/-- **The factorization of a web is the tensor product** over all rows `r` of the factorizations
`R → R → R` with the maps `U_r` and `e_r(X) - e_r(Y)`, where `R` is the polynomial ring of all
segments: the differential of `x₁ ⊗ ⋯ ⊗ x_m`, for `x_r` of the parity `p r`, is the sum over `r` of
`± x₁ ⊗ ⋯ ⊗ d x_r ⊗ ⋯ ⊗ x_m`, the sign being that of the parities before `r`. -/
theorem exists_equiv_tensor_rows (N : ℕ) :
    ∃ e : (⨂[MvPolynomial W.Var k] _ : Fin W.numRows, (Fin 2 → MvPolynomial W.Var k)) ≃ₗ[
        MvPolynomial W.Var k] W.Space k,
      ∀ (p : Fin W.numRows → Fin 2) (x : Fin W.numRows → Fin 2 → MvPolynomial W.Var k),
        (∀ r i, i ≠ p r → x r i = 0) →
          W.differential k N (e (⨂ₜ[_] r, x r)) =
            ∑ r, (-1 : MvPolynomial W.Var k) ^ (∑ s with s < r, (p s : ℕ)) •
              e (⨂ₜ[_] s, Function.update x r
                ![W.rowRight k r * x r 1, W.rowLeft k N r * x r 0] s) := by
  let R := MvPolynomial W.Var k
  let b := Basis.piTensorProduct fun _ : Fin W.numRows => Pi.basisFun R (Fin 2)
  let e := b.equiv (Finsupp.basisSingleOne (R := R)) (finsetEquiv W.numRows)
  have he (p : Fin W.numRows → Fin 2) (c : Fin W.numRows → R) :
      e (⨂ₜ[R] r, Pi.single (p r) (c r)) = Finsupp.single (finsetEquiv _ p) (∏ r, c r) := by
    have h : (⨂ₜ[R] r, (Pi.single (p r) (c r) : Fin 2 → R)) = (∏ r, c r) • b p := by
      rw [Basis.piTensorProduct_apply, ← MultilinearMap.map_smul_univ]
      refine congrArg _ (funext fun r => ?_)
      rw [Pi.basisFun_apply, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h, map_smul, Module.Basis.equiv_apply, Finsupp.coe_basisSingleOne, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  clear_value e
  refine ⟨e, fun p x hx => ?_⟩
  have hx' : x = fun r => Pi.single (p r) (x r (p r)) := funext fun r => funext fun i => by
    by_cases h : i = p r
    · rw [h, Pi.single_eq_same]
    · rw [hx r i h, Pi.single_eq_of_ne h]
  have key (r : Fin W.numRows) : (fun s => Function.update x r
      ![W.rowRight k r * x r 1, W.rowLeft k N r * x r 0] s) = fun s =>
        Pi.single (Function.update p r (p r + 1) s) (Function.update (fun s => x s (p s)) r
          ((if r ∈ finsetEquiv _ p then W.rowRight k r else W.rowLeft k N r) * x r (p r)) s) := by
    funext s
    rcases eq_or_ne s r with rfl | h
    · simp only [Function.update_self]
      have hm : s ∈ finsetEquiv _ p ↔ p s = 1 := by simp [finsetEquiv]
      by_cases hp : p s = 1
      · rw [if_pos (hm.2 hp), hp, hx s 0 (by rw [hp]; decide)]
        funext i
        fin_cases i <;> simp
      · have hp : p s = 0 := by omega
        rw [if_neg (by rw [hm, hp]; decide), hp, hx s 1 (by rw [hp]; decide)]
        funext i
        fin_cases i <;> simp
    · simp only [Function.update_of_ne h]
      exact congrFun hx' s
  have hl : e (⨂ₜ[R] r, x r) = Finsupp.single (finsetEquiv _ p) (∏ r, x r (p r)) := by
    rw [← he]
    exact congrArg (fun y => e (PiTensorProduct.tprod R y)) hx'
  refine (congrArg _ hl).trans ?_
  rw [differential_eq, koszul, Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [key, he, Finsupp.smul_single, Finsupp.smul_single]
  rw [finsetEquiv_update, ← card_filter_finsetEquiv, Finset.prod_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase Finset.univ (fun r => x r (p r)) (Finset.mem_univ r)]
  exact congrArg (Finsupp.single _) ((mul_left_comm _ _ _).trans
    (congrArg _ ((mul_comm _ _).trans (mul_assoc _ _ _).symm)))

end FoamCat.MarkedWeb
