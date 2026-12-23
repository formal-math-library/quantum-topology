import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutator
import Canon.Published3.QuantumGroup.IteratedQCommutator

/-!
# Iterated commutators with powers of a unit

`Published3.QuantumGroup.iteratedQCommutator` is the iterated braided commutator of two elements for
a braiding of diagonal type with any two scalars `p` and `r`. `Canon.qCommIter` takes a unit `v` and
an integer `a`, and its scalars are the powers `v ^ (a + 2 m)`. It is the case `p = v ^ 2` and
`r = v ^ a`, the one of a quantum group.

## Main results

* `Published.Links.IteratedCommutator.qCommIter_eq`: the two commutators are equal.
-/

namespace Published.Links.IteratedCommutator

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- `Canon.qCommIter` agrees with `Published3.QuantumGroup.iteratedQCommutator` for the scalars
`p = v ^ 2` and `r = v ^ a`, for every unit `v`, every integer `a` and every number of steps. -/
theorem qCommIter_eq (v : kˣ) (a : ℤ) (x y : A) (m : ℕ) :
    Canon.qCommIter v a x y m =
      Published3.QuantumGroup.iteratedQCommutator ((v ^ 2 : kˣ) : k) ((v ^ a : kˣ) : k) x y m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hv : v ^ (a + 2 * m) = v ^ a * (v ^ 2) ^ m := by
      rw [zpow_add, ← pow_mul, ← zpow_natCast v (2 * m)]
      norm_cast
    rw [Canon.qCommIter, ih, hv, Units.val_mul, Units.val_pow_eq_pow_val (v ^ 2)]
    rfl

end Published.Links.IteratedCommutator
