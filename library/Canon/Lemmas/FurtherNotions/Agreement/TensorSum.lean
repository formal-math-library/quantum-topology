import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finite.Prod
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Sums of tensor products of operators

The operators on `V ⊗ W` in the formula for the universal R-matrix are sums of tensor products of
operators on `V` and on `W`.

## Main results

* `FurtherNotions.finsum_smul_map_tmul`: if `P x`, `Q y` are the projections onto the summands of two
  graded spaces, the operator `∑ c (x, y) P x ⊗ Q y` multiplies the tensor of vectors of degrees `x`
  and `y` by `c (x, y)`.
* `FurtherNotions.finsum_smul_map_eq_sum`: a sum `∑ c n E n ⊗ F n` in which only finitely many of the
  `E n` are not zero.
* `FurtherNotions.finsum_smul_map_lsmul_tmul`: the value of `∑ c n x ^ n ⊗ y ^ n`, for two elements `x`
  and `y` of an algebra that acts on `V` and `W`.
-/

open scoped TensorProduct

namespace FurtherNotions

variable {k V W X Y : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A finite sum of operators, applied to a vector. -/
theorem finsum_end_apply {ι : Type*} {f : ι → Module.End k V} (hf : (Function.support f).Finite)
    (v : V) : (∑ᶠ i, f i) v = ∑ᶠ i, f i v :=
  (LinearMap.applyₗ v).toAddMonoidHom.map_finsum hf

/-- The operator `∑ c (x, y) P x ⊗ Q y` multiplies `v ⊗ w` by `c (x, y)`, if `P x` and `Q y` are the
only ones of the operators that do not kill `v` and `w`, and fix them. -/
theorem finsum_smul_map_tmul {P : X → Module.End k V} {Q : Y → Module.End k W}
    (hP : (Function.support P).Finite) (hQ : (Function.support Q).Finite) (c : X × Y → k) {x : X}
    {y : Y} {v : V} {w : W} (hv : P x v = v) (hv' : ∀ x' ≠ x, P x' v = 0) (hw : Q y w = w)
    (hw' : ∀ y' ≠ y, Q y' w = 0) :
    (∑ᶠ p : X × Y, c p • TensorProduct.map (P p.1) (Q p.2)) (v ⊗ₜ[k] w) = c (x, y) • v ⊗ₜ[k] w := by
  rw [finsum_end_apply, finsum_eq_single _ (x, y)]
  · rw [LinearMap.smul_apply, TensorProduct.map_tmul, hv, hw]
  · rintro ⟨x', y'⟩ h
    rw [LinearMap.smul_apply, TensorProduct.map_tmul]
    by_cases hx : x' = x
    · subst hx
      rw [hw' y' fun h' => h (by rw [h']), TensorProduct.tmul_zero, smul_zero]
    · rw [hv' x' hx, TensorProduct.zero_tmul, smul_zero]
  · refine (hP.prod hQ).subset fun p hp => ⟨fun h => hp ?_, fun h => hp ?_⟩
    · simp only [h, TensorProduct.map_zero_left, smul_zero]
    · simp only [h, TensorProduct.map_zero_right, smul_zero]

/-- The operator `∑ c n E n ⊗ F n`, if `E n` is zero for `n ≥ N`. -/
theorem finsum_smul_map_eq_sum {E : ℕ → Module.End k V} (F : ℕ → Module.End k W) (c : ℕ → k) {N : ℕ}
    (hE : ∀ n, N ≤ n → E n = 0) :
    ∑ᶠ n, c n • TensorProduct.map (E n) (F n) =
      ∑ n ∈ Finset.range N, c n • TensorProduct.map (E n) (F n) := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hn (by simp only [hE n (not_lt.1 h), TensorProduct.map_zero_left, smul_zero])

/-- The value of `∑ c n x ^ n ⊗ y ^ n` on a tensor, if `x ^ N` is zero on `V`. -/
theorem finsum_smul_map_lsmul_tmul {A : Type*} [Ring A] [Algebra k A] [Module A V]
    [IsScalarTower k A V] [Module A W] [IsScalarTower k A W] (c : ℕ → k) {x : A} (y : A) {N : ℕ}
    (hx : ∀ v : V, x ^ N • v = 0) (v : V) (w : W) :
    (∑ᶠ n : ℕ, c n • TensorProduct.map (Algebra.lsmul k k V (x ^ n)) (Algebra.lsmul k k W (y ^ n)))
        (v ⊗ₜ[k] w) =
      ∑ n ∈ Finset.range N, c n • (x ^ n • v) ⊗ₜ[k] (y ^ n • w) := by
  rw [finsum_smul_map_eq_sum (N := N) _ _ fun n hn => LinearMap.ext fun v' => ?_,
    LinearMap.sum_apply]
  · rfl
  · change x ^ n • v' = 0
    rw [← Nat.sub_add_cancel hn, pow_add, mul_smul, hx, smul_zero]

end FurtherNotions
