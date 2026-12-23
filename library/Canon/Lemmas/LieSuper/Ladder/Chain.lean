import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Sums over chains

A sum over the families `f 0, …, f m` of elements of a finite type, of a product of weights of
the members, of weights of the pairs of consecutive members and of two weights of the ends, is
computed by induction on `m`: the first member is summed out against the weight of the first
pair.

## Main definitions

* `Jacobi.chainSum`: the sum over chains.

## Main results

* `Jacobi.chainSum_succ`: the sum over chains with one more member.
-/

namespace Jacobi

variable {R : Type*} [CommSemiring R] {X : Type*} [Fintype X]

/-- The sum over the chains `f 0, …, f m` of elements of `X` of the product of `u (f 0)`, of the
weights `w (f i)` of all members, of the weights `T (f i) (f (i + 1))` of the pairs of
consecutive members, and of `v (f m)`. -/
def chainSum (w : X → R) (T : X → X → R) (m : ℕ) (u v : X → R) : R :=
  ∑ f : Fin (m + 1) → X, u (f 0) * (∏ i, w (f i)) *
    (∏ i : Fin m, T (f i.castSucc) (f i.succ)) * v (f (Fin.last m))

/-- The sum over the chains with one member. -/
theorem chainSum_zero (w : X → R) (T : X → X → R) (u v : X → R) :
    chainSum w T 0 u v = ∑ x, u x * w x * v x := by
  unfold chainSum
  rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

/-- The sum over the chains with one more member: the first member is summed out. -/
theorem chainSum_succ (w : X → R) (T : X → X → R) (m : ℕ) (u v : X → R) :
    chainSum w T (m + 1) u v = chainSum w T m (fun y => ∑ x, u x * w x * T x y) v := by
  unfold chainSum
  rw [← (Fin.consEquiv fun _ : Fin (m + 2) => X).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i : Fin (m + 1) => T _ _)]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
    ← Fin.succ_castSucc, ← Fin.succ_last]
  ring

/-- The sum over chains is additive in the weight of the first member. -/
theorem chainSum_sum_left {ι : Type*} (s : Finset ι) (w : X → R) (T : X → X → R) (m : ℕ)
    (u : ι → X → R) (v : X → R) :
    chainSum w T m (fun x => ∑ e ∈ s, u e x) v = ∑ e ∈ s, chainSum w T m (u e) v := by
  unfold chainSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

/-- A combination of sums over chains is the sum over chains for the combination of the weights
of the first member. -/
theorem sum_mul_chainSum {ι : Type*} (s : Finset ι) (c : ι → R) (w : X → R) (T : X → X → R)
    (m : ℕ) (u : ι → X → R) (v : X → R) :
    ∑ e ∈ s, c e * chainSum w T m (u e) v =
      chainSum w T m (fun x => ∑ e ∈ s, c e * u e x) v := by
  unfold chainSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by ring

end Jacobi
