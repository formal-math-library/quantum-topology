/-
The algebras of the triplet of a morphism out of a Drinfeld double, read in the Hopf algebra.
-/
import Canon.Hopf.DoubleTriplet
import Canon.Lemmas.Hopf.TripletToDouble

/-!
# The algebras of the triplet of a double

In the triplet of `φ : D(H) → K` the first algebra multiplies forms on `H` in the reversed order,
the second multiplies as `H` does and is read through the morphism, and the third multiplies
forms on `K` in their own order.

## Main results

* `HandleCalculus.doubleTriplet_mul_algA`
* `HandleCalculus.doubleTriplet_mul_algC`
* `HandleCalculus.apply_inl_mul_inr_eq_sum`: the morphism is the product of its two restrictions,
  read in the pairings.
* `HandleCalculus.eq_of_doubleTriplet_pairings`: the pairings determine the morphism.
-/

open Coalgebra TensorProduct Hopf

namespace HandleCalculus

universe u

variable {k H K : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]

/-- A product in the first algebra at `h` is the second factor at the first leg of `h` times
the first factor at the second leg. -/
theorem doubleTriplet_mul_algA (φ : DrinfeldDouble k H →ₐc[k] K)
    (x y : (doubleTriplet φ).algA) (h : H) :
    (doubleTriplet φ).pairAB (x * y) h = ∑ i ∈ (ℛ k h).index,
      (doubleTriplet φ).pairAB y ((ℛ k h).left i) *
        (doubleTriplet φ).pairAB x ((ℛ k h).right i) := by
  refine ((doubleTriplet φ).isTriplet.1.mul_left x y h).trans ?_
  change LinearMap.mul' k k (TensorProduct.map _ _
    (TensorProduct.comm k H H (comul (R := k) (A := H) h))) = _
  rw [← (ℛ k h).eq]
  simp only [map_sum, TensorProduct.comm_tmul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A product in the third algebra, paired with an element of `H`, is split along the coproduct
of `H` in the order of the factors. -/
theorem doubleTriplet_mul_algC (φ : DrinfeldDouble k H →ₐc[k] K)
    (p q : (doubleTriplet φ).algC) (h : H) :
    (doubleTriplet φ).pairBC h (p * q) = ∑ i ∈ (ℛ k h).index,
      (doubleTriplet φ).pairBC ((ℛ k h).left i) p *
        (doubleTriplet φ).pairBC ((ℛ k h).right i) q := by
  refine ((doubleTriplet φ).isTriplet.2.mul_right h p q).trans ?_
  change LinearMap.mul' k k (TensorProduct.map _ _
    (TensorProduct.comm k H H (comul (R := k) (A := H) h))) = _
  rw [← (ℛ k h).eq]
  simp only [map_sum, TensorProduct.comm_tmul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A form on `K` at the image of `q h` is the sum over its coproduct of the third pairing at `q`
times the second at `h`. -/
theorem apply_inl_mul_inr_eq_sum (φ : DrinfeldDouble k H →ₐc[k] K) (q : Dual k H) (h : H)
    (p : Dual k K) :
    p (φ (DrinfeldDouble.inl k H q * DrinfeldDouble.inr k H h)) = ∑ i ∈ (ℛ k p).index,
      (doubleTriplet φ).pairCA ((ℛ k p).left i) q *
        (doubleTriplet φ).pairBC h ((ℛ k p).right i) := by
  rw [map_mul, ← Dual.dualDistrib_comul_tmul k K p]
  refine (congrArg (fun t => Dual.dualDistrib k K t (_ ⊗ₜ[k] _)) (ℛ k p).eq.symm).trans ?_
  simp only [map_sum, LinearMap.sum_apply, Dual.dualDistrib_tmul]
  rfl

/-- **The pairings of the triplet determine the morphism out of the double.** -/
theorem eq_of_doubleTriplet_pairings {φ ψ : DrinfeldDouble k H →ₐc[k] K}
    (hBC : ∀ (h : H) (p : Dual k K),
      (doubleTriplet φ).pairBC h p = (doubleTriplet ψ).pairBC h p)
    (hCA : ∀ (p : Dual k K) (q : Dual k H),
      (doubleTriplet φ).pairCA p q = (doubleTriplet ψ).pairCA p q) : φ = ψ := by
  refine DFunLike.ext φ ψ fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero φ).trans (map_zero ψ).symm
  | add x y hx hy =>
    exact (map_add φ x y).trans ((congr_arg₂ _ hx hy).trans (map_add ψ x y).symm)
  | tmul q h =>
    rw [← DrinfeldDouble.inl_mul_inr]
    refine eq_of_forall_dual_eq (k := k) fun p => ?_
    rw [apply_inl_mul_inr_eq_sum, apply_inl_mul_inr_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hBC, hCA]

end HandleCalculus
