/-
Two classes pass to the face of a complex that a chain map sends isomorphically.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Algebra

/-!
# Two classes on a face

A chain map from a complex that is zero off a face and has an inverse on the face makes the square
block of the face conjugate to the target, so the block has two classes when the target has.

## Main results

* `FloerTheory.TorsionNonvanishing.HasTwoClasses.submatrix_of_chainMap`: the transfer.
-/

open Matrix

namespace FloerTheory.TorsionNonvanishing

variable {A : Type*} [CommRing A] {G G' : Type*} [Fintype G] [Fintype G'] [DecidableEq G]
  [DecidableEq G']

/-- **Two classes on a face**: a chain map to a complex with two classes that is zero off `p` and
invertible on it. -/
theorem HasTwoClasses.submatrix_of_chainMap {M : Matrix G G A} {M' : Matrix G' G' A}
    {T : Matrix G' G A} (p : G → Prop) [DecidablePred p] (hT : M' * T = T * M)
    (h0 : ∀ v x, ¬ p x → T v x = 0) {Q : Matrix {x // p x} G' A}
    (hQP : Q * T.submatrix id (Subtype.val : {x // p x} → G) = 1)
    (hPQ : T.submatrix id (Subtype.val : {x // p x} → G) * Q = 1)
    (h : HasTwoClasses M') :
    HasTwoClasses (M.submatrix (Subtype.val : {x // p x} → G) Subtype.val) := by
  refine h.of_inverse (Matrix.ext fun v y => ?_) hQP hPQ
  have e : (M' * T) v y.1 = (T * M) v y.1 := by rw [hT]
  simp only [mul_apply, submatrix_apply, id_eq] at e ⊢
  rw [e, ← Fintype.sum_subtype_add_sum_subtype p fun x => T v x * M x y.1,
    add_eq_left]
  exact Finset.sum_eq_zero fun x _ => by rw [h0 v x.1 x.2, zero_mul]

end FloerTheory.TorsionNonvanishing
