import Canon.Lemmas.SmallIndexSubfactors.SuThree.Graph
import Canon.QuantumGroup.QNumber

/-!
# The eigenvalue of the `su(3)₄` graph as a quantum integer

With `c = 2 cos (π / 7)`, the element `SmallIndexSubfactors.SuThree.three` of `ℤ[c]` is `c² - 1`,
and `SmallIndexSubfactors.SuThree.β` is the real number that it stands for. They are the quantum
integer `[3]_v` of `QuantumGroup.qInt` for `v + v⁻¹ = c`.

## Main results

* `Published2.Links.QuantumThree.map_three`: the element of `ℤ[c]`.
* `Published2.Links.QuantumThree.ofReal_β`: the real number, with `v = exp (π i / 7)`.
-/

open SmallIndexSubfactors SmallIndexSubfactors.SuThree QuantumGroup

namespace Published2.Links.QuantumThree

/-- The quantum integer `[3]_v` is `(v + v⁻¹)² - 1`. -/
theorem qInt_three {R : Type*} [CommRing R] (v : Rˣ) :
    qInt v 3 = ((v : R) + (v⁻¹ : Rˣ)) ^ 2 - 1 := by
  have h : (v : R) * (v⁻¹ : Rˣ) = 1 := v.mul_inv
  have h2 : ((v ^ (-2 : ℤ) : Rˣ) : R) = (v⁻¹ : Rˣ) ^ 2 := by
    rw [zpow_neg, ← inv_zpow, ← Units.val_pow_eq_pow_val]
    rfl
  have h3 : ((v ^ (2 : ℤ) : Rˣ) : R) = (v : R) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val]
    rfl
  have : qInt v 3 = ((v ^ (2 : ℤ) : Rˣ) : R) + 1 + ((v ^ (-2 : ℤ) : Rˣ) : R) := by
    simp [qInt, Finset.sum_range_succ, show Int.sign 3 = 1 from rfl]
  rw [this, h2, h3]
  linear_combination -2 * h

/-- **The element `three` of `ℤ[c]` is the quantum integer `[3]`.** Every homomorphism from `ℤ[c]`
to a commutative ring that sends `c` to `v + v⁻¹` for a unit `v` sends `three` to `[3]_v`. -/
theorem map_three {R : Type*} [CommRing R] (φ : SpinOne.CellRing →+* R) (v : Rˣ)
    (hv : φ SpinOne.CellRing.gen = (v : R) + (v⁻¹ : Rˣ)) : φ three = qInt v 3 := by
  have h : three = SpinOne.CellRing.gen * SpinOne.CellRing.gen + -1 := by decide
  rw [h, map_add, map_mul, map_neg, map_one, hv, qInt_three]
  ring

/-- **The eigenvalue is the quantum integer `[3]`** at `v = exp (π i / 7)`. -/
theorem ofReal_β :
    (β : ℂ) =
      qInt (Units.mk0 (Complex.exp (Real.pi / 7 * Complex.I)) (Complex.exp_ne_zero _)) 3 := by
  refine map_three (Complex.ofRealHom.comp SpinOne.value) _ ?_
  rw [RingHom.comp_apply, SpinOne.value_gen, root_eq_two_cos, Complex.ofRealHom_eq_coe,
    Units.val_inv_eq_inv_val, Units.val_mk0, ← Complex.exp_neg]
  push_cast
  rw [Complex.two_cos, neg_mul]

end Published2.Links.QuantumThree
