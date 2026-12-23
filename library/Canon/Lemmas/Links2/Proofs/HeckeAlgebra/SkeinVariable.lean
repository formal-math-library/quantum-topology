import Canon.Lemmas.LMOV.Congruence.Basic
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The skein variable and the differences `s ^ n - s ^ (-n)`

The proof of the integrality theorem of Labastida, Mariño, Ooguri and Vafa uses the differences
`{n} = s ^ n - s ^ (-n)` of a unit `s`, and for `n = 1` the variable `z` of the skein relation. They
are the official products `{n}_1` with one factor, of `balancedFallingProd`.

## Main results

* `Published2.Links.SkeinVariable.skeinE_eq`: the differences, for every natural number `n`.
* `Published2.Links.SkeinVariable.skeinZ_eq`: the skein variable.
-/

open LMOV.Congruence

namespace Published2.Links.SkeinVariable

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- **The difference** `s ^ n - s ^ (-n)` is the official `{n}`, a product with one factor. -/
theorem skeinE_eq (n : ℕ) : skeinE s n = balancedFallingProd s n 1 := by
  rw [balancedFallingProd, Finset.prod_range_one, Nat.cast_zero, sub_zero, balancedNum, zpow_neg,
    zpow_natCast, skeinE]

/-- **The variable of the skein relation** `s - s⁻¹` is the official `{1}`. -/
theorem skeinZ_eq : skeinZ s = balancedFallingProd s 1 1 := by
  rw [← Nat.cast_one, ← skeinE_eq, skeinE, pow_one, skeinZ]

end Published2.Links.SkeinVariable
