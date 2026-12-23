/-
Hopf triplets with the counits as middle pairing.
-/
import Canon.Hopf.Triplet

/-!
# Triplets with a trivial middle pairing

In a triplet whose middle pairing is the product of the counits the forms that the two other
pairings send to the first algebra commute on every element of it.

## Main results

* `HandleCalculus.sum_legs_comm_of_counit`.
-/

open Coalgebra

noncomputable section

namespace HandleCalculus

universe u

variable {k : Type u} [Field k]

private theorem sum_counit_right {M : Type u} [AddCommGroup M] [Module k M] [Coalgebra k M]
    (F : M →ₗ[k] k) (m : M) :
    ∑ j ∈ (ℛ k m).index, F ((ℛ k m).left j) * counit (R := k) ((ℛ k m).right j) = F m := by
  have h := congrArg (TensorProduct.lift (LinearMap.mul k k ∘ₗ F))
    (Coalgebra.sum_tmul_counit_eq (R := k) (ℛ k m))
  rw [map_sum] at h
  simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.mul_apply', mul_one] at h
  exact h

private theorem sum_counit_left {M : Type u} [AddCommGroup M] [Module k M] [Coalgebra k M]
    (F : M →ₗ[k] k) (m : M) :
    ∑ j ∈ (ℛ k m).index, F ((ℛ k m).right j) * counit (R := k) ((ℛ k m).left j) = F m := by
  simpa [mul_comm] using congrArg F (Coalgebra.sum_counit_smul (ℛ k m))

/-- In a bundled triplet with the counits in the middle the two outer images commute. -/
theorem sum_legs_comm_of_counit (T : Hopf.Triplet k)
    (hQ : ∀ b c, T.pairBC b c = counit (R := k) b * counit (R := k) c)
    (a : T.algA) (b : T.algB) (c : T.algC) :
    ∑ i ∈ (ℛ k a).index, T.pairAB ((ℛ k a).right i) b * T.pairCA c ((ℛ k a).left i) =
      ∑ i ∈ (ℛ k a).index, T.pairAB ((ℛ k a).left i) b * T.pairCA c ((ℛ k a).right i) := by
  have e := T.isTriplet.compat a b c
  simp only [hQ] at e
  refine Eq.trans ?_ (e.trans ?_) <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [← sum_counit_right (T.pairAB ((ℛ k a).right i)) b,
      ← LinearMap.flip_apply T.pairCA c ((ℛ k a).left i),
      ← sum_counit_left (T.pairCA.flip ((ℛ k a).left i)) c, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
      simp only [LinearMap.flip_apply]; ring
  · rw [← sum_counit_left (T.pairAB ((ℛ k a).left i)) b,
      ← LinearMap.flip_apply T.pairCA c ((ℛ k a).right i),
      ← sum_counit_right (T.pairCA.flip ((ℛ k a).right i)) c, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
      simp only [LinearMap.flip_apply]; ring

end HandleCalculus

end
