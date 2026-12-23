/-
The signed count of a quadratic form over the field with two elements and its Gauss sum.
-/
import Canon.Algebra.QuadraticForm.GaussSum
import Canon.Lemmas.QuadraticForm.SignedCount

/-!
# Signed counts of quadratic forms over the field with two elements

`QuadraticForm.signedCount Q` is the number of vectors on which the form `Q` vanishes less the
number of those where it is `1`.  This is the Gauss sum of the finite group of all vectors with
the quadratic form `(-1) ^ Q`, whose values are `1` and `-1`.

## Main results

* `Published2.Links.QuadraticForm.signedCount_eq_gaussSum`: the signed count is the Gauss sum
  `PreMetricGroup.gaussSum` of every pre-metric group with the form `(-1) ^ Q`, for both signs of
  the exponent.
-/

namespace Published2.Links.QuadraticForm

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- **The signed count is the Gauss sum** of a pre-metric group whose form is `(-1) ^ Q`. -/
theorem signedCount_eq_gaussSum (Q : QuadraticForm (ZMod 2) V) (G : PreMetricGroup ℤˣ)
    (e : G.carrier ≃+ V) (h : ∀ a, Additive.toMul (G.form a) = (-1) ^ (Q (e a)).val) (ε : ℤˣ) :
    Q.signedCount = G.gaussSum ε := by
  have : Fintype G.carrier := Fintype.ofEquiv V e.symm
  have key : ∀ a : ZMod 2, QuadraticForm.zmodTwoSign a = (-1) ^ a.val := by decide
  rw [PreMetricGroup.gaussSum, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv e.toEquiv _ _ fun a => ?_).symm
  rw [h]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [key]

end Published2.Links.QuadraticForm
