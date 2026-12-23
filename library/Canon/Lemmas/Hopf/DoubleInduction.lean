/-
Induction on the Drinfeld double, and conjugation by its group-like elements.
-/
import Canon.Lemmas.Hopf.DoubleGroupLike
import Canon.Lemmas.Hopf.DoubleRMatrix

/-!
# Induction on the Drinfeld double

The products `(f ⊗ 1) (1 ⊗ h)` span the Drinfeld double, and a group-like element of `H` moves
past a linear form by conjugation.

## Main results

* `Hopf.DrinfeldDouble.induction_inl_mul_inr`: induction over the products of a form and an
  element.
* `Hopf.DrinfeldDouble.inr_mul_inl_of_isGroupLikeElem`: the commutation with a group-like element.
-/

open TensorProduct

namespace Hopf

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Every element of the Drinfeld double is a sum of products `(f ⊗ 1) (1 ⊗ h)`: a property that
holds for these products and is stable under sums holds for all elements. -/
theorem induction_inl_mul_inr {p : DrinfeldDouble k H → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ f h, p (inl k H f * inr k H h))
    (z : DrinfeldDouble k H) : p z := by
  have key : ∀ t : Dual k H ⊗[k] H, p t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact h0
    | tmul f h =>
      have := hmul f h
      rwa [inl_mul_inr] at this
    | add x y hx hy => exact hadd x y hx hy
  exact key z

/-- A group-like element `h` of `H` acts on the linear forms by conjugation:
`(1 ⊗ h) (f ⊗ 1) = (f (S h * · * h) ⊗ 1) (1 ⊗ h)`. -/
theorem inr_mul_inl_of_isGroupLikeElem {h : H} (hh : IsGroupLikeElem k h) (f : Dual k H) :
    inr k H h * inl k H f =
      inl k H (Hopf.translate k (HopfAlgebra.antipode k h) h f) * inr k H h := by
  rw [inl_mul_inr]
  change mul k H ((1 : Dual k H) ⊗ₜ[k] h) (f ⊗ₜ[k] 1) = _
  rw [mul_eq_doubleMul]
  exact (doubleMul_one_tmul_tmul_one_of_isGroupLikeElem _ _ hh f).trans
    (by rw [antipodeInv_of_isGroupLikeElem (antipodeInv_antipode k H) hh])

end DrinfeldDouble

end Hopf
