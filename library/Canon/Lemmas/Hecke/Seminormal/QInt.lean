import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Quantum integers

For an element `q` of a field and an integer `d`, the quantum integer
`HeckeAlgebraB.Seminormal.qInt q d` is `(q ^ d - 1) / (q - 1)`, read as `d` for `q = 1`. For
`q ≠ 0` it satisfies `qInt q (d + 1) = 1 + q * qInt q d`, and for a natural number `d` it is
`1 + q + ⋯ + q ^ (d - 1)`.

The parameter `q` is called generic (`HeckeAlgebraB.Seminormal.IsGeneric`) when it is not zero
and no quantum integer `qInt q d` with `d ≠ 0` vanishes; then `qInt q` is injective.
-/

namespace HeckeAlgebraB

namespace Seminormal

variable {k : Type*} [Field k]

open scoped Classical in
/-- The quantum integer `[d] = (q ^ d - 1) / (q - 1)` for an integer `d`; for `q = 1` it is `d`. -/
noncomputable def qInt (q : k) (d : ℤ) : k :=
  if q = 1 then (d : k) else (q ^ d - 1) / (q - 1)

/-- The quantum integer `[0]` is zero. -/
@[simp]
theorem qInt_zero (q : k) : qInt q 0 = 0 := by
  unfold qInt
  split_ifs <;> simp

/-- The recursion `[d + 1] = 1 + q [d]`. -/
theorem qInt_add_one {q : k} (hq : q ≠ 0) (d : ℤ) : qInt q (d + 1) = 1 + q * qInt q d := by
  unfold qInt
  split_ifs with h
  · subst h
    push_cast
    ring
  · have h' : q - 1 ≠ 0 := sub_ne_zero.2 h
    rw [zpow_add_one₀ hq]
    field_simp
    ring

/-- The quantum integer `[1]` is one. -/
@[simp]
theorem qInt_one {q : k} (hq : q ≠ 0) : qInt q 1 = 1 := by
  have := qInt_add_one hq 0
  simpa using this

/-- The difference of two quantum integers: `[a] - [b] = q ^ b [a - b]`. -/
theorem qInt_sub_qInt {q : k} (hq : q ≠ 0) (a b : ℤ) :
    qInt q a - qInt q b = q ^ b * qInt q (a - b) := by
  unfold qInt
  split_ifs with h
  · subst h
    push_cast
    simp
  · have h' : q - 1 ≠ 0 := sub_ne_zero.2 h
    rw [zpow_sub₀ hq]
    have hb : q ^ b ≠ 0 := zpow_ne_zero b hq
    field_simp
    ring

/-- The quantum integer of a natural number is the geometric sum `1 + q + ⋯ + q ^ (d - 1)`. -/
theorem qInt_natCast (q : k) (d : ℕ) : qInt q (d : ℤ) = ∑ i ∈ Finset.range d, q ^ i := by
  unfold qInt
  split_ifs with h
  · subst h
    simp
  · rw [zpow_natCast, geom_sum_eq h]

/-- The quantum integer of a negative integer: `[-d] = - q ^ (-d) [d]`. -/
theorem qInt_neg {q : k} (hq : q ≠ 0) (d : ℤ) : qInt q (-d) = -(q ^ (-d) * qInt q d) := by
  have := qInt_sub_qInt hq 0 (-d)
  simp only [qInt_zero, zero_sub, sub_neg_eq_add, zero_add] at this
  rw [← this, neg_neg]

/-- A parameter `q` of a field is generic when it is not zero and no quantum integer `[d]` with
`d ≠ 0` vanishes: `q = 1` in characteristic zero, or `q` not a root of unity. -/
def IsGeneric (q : k) : Prop :=
  q ≠ 0 ∧ ∀ d : ℤ, d ≠ 0 → qInt q d ≠ 0

/-- A generic parameter is not zero. -/
theorem IsGeneric.ne_zero {q : k} (hq : IsGeneric q) : q ≠ 0 := hq.1

/-- For a generic parameter the quantum integers of distinct integers are distinct. -/
theorem IsGeneric.qInt_injective {q : k} (hq : IsGeneric q) : Function.Injective (qInt q) := by
  intro a b h
  by_contra hab
  have h' := qInt_sub_qInt hq.1 a b
  rw [h, sub_self] at h'
  rcases mul_eq_zero.1 h'.symm with h'' | h''
  · exact zpow_ne_zero b hq.1 h''
  · exact hq.2 (a - b) (sub_ne_zero.2 hab) h''

/-- For a generic parameter `1 + q ≠ 0`. -/
theorem IsGeneric.one_add_ne_zero {q : k} (hq : IsGeneric q) : 1 + q ≠ 0 := by
  have h := hq.2 2 (by norm_num)
  have h' := qInt_add_one hq.1 1
  rw [qInt_one hq.1, mul_one] at h'
  norm_num at h'
  rwa [h'] at h

end Seminormal

end HeckeAlgebraB
