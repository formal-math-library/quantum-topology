/-
One line passes to the face of a complex that a chain map sends isomorphically.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Isomorphisms

/-!
# One line on a face

A chain map from a complex that is zero off a face and has an inverse on the face makes the square
block of the face conjugate to the target, so the block has one line when the target has.

## Main results

* `FloerTheory.TwistedInfinity.HasOneLine.submatrix_of_chainMap`
-/

open Matrix

namespace FloerTheory.TwistedInfinity

variable {A : Type*} [CommRing A] {χ : A →+* ℤ} {G G' : Type*} [Fintype G] [Fintype G']
  [DecidableEq G']

/-- **One line on a face**: a chain map to a complex with one line that is zero off `p` and
invertible on it. -/
theorem HasOneLine.submatrix_of_chainMap {M : Matrix G G A} {M' : Matrix G' G' A}
    {T : Matrix G' G A} (p : G → Prop) [Fintype {x // p x}] [DecidableEq {x // p x}]
    (hT : M' * T = T * M) (h0 : ∀ v x, ¬p x → T v x = 0) {Q : Matrix {x // p x} G' A}
    (hQP : Q * T.submatrix id (Subtype.val : {x // p x} → G) = 1)
    (hPQ : T.submatrix id (Subtype.val : {x // p x} → G) * Q = 1) (h : HasOneLine χ M') :
    HasOneLine χ (M.submatrix (Subtype.val : {x // p x} → G) Subtype.val) := by
  classical
  set P := T.submatrix id (Subtype.val : {x // p x} → G) with hP
  set N := M.submatrix (Subtype.val : {x // p x} → G) Subtype.val
  have hN : M' * P = P * N := Matrix.ext fun v y => by
    have e : (M' * T) v y.1 = (T * M) v y.1 := by rw [hT]
    simp only [hP, N, mul_apply, submatrix_apply, id_eq] at e ⊢
    rw [e, ← Finset.sum_subtype (Finset.univ.filter p) (by simp) fun x => T v x * M x y.1]
    exact (Finset.sum_filter_of_ne fun x _ hx => by
      by_contra hp
      exact hx (by rw [h0 v x hp, zero_mul])).symm
  have hQ : N * Q = Q * M' := by
    rw [← Matrix.one_mul (N * Q), ← hQP, Matrix.mul_assoc, ← Matrix.mul_assoc P, ← hN,
      Matrix.mul_assoc M', hPQ, Matrix.mul_one]
  refine h.of_linearEquiv (toLin'OfInv hPQ hQP) fun v => ?_
  simp [toLin'OfInv, hQ]

end FloerTheory.TwistedInfinity
