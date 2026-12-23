/-
Right-negative monomials: the version of the proofs and the official one.
-/
import Canon.Lemmas.QuantumAffine.RightNegative
import Canon.Published2.QCharacter.RightNegative
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.GroupTheory.OrderOfElement

/-!
# Right-negative monomials

`QuantumAffine.RightNegative` counts the monomial `1` as right-negative, since the right-negative
exponents are to be closed under multiples; the official `Published2.QCharacter.IsRightNegative`
does not.  If `q` has finite order, then no point of a string is the rightmost one; the first notion
then allows no other monomial, and the second one allows all of them.

## Main results

* `Published2.Links.QCharacter.rightNegative_iff`: the exact relation of the two notions.
* `Published2.Links.QCharacter.isRightNegative_iff`: for `q` of infinite order, the official notion
  is that of the proofs for monomials other than `1`.
-/

namespace Published2.Links.QCharacter

open Published2.QCharacter

variable {I G : Type*} [CommGroup G] {q : G} {m : I × G →₀ ℤ}

/-- **Right-negative monomials.**  A monomial is right-negative in the sense of the proofs exactly
when it is `1`, or `q` has infinite order and the monomial is officially right-negative. -/
theorem rightNegative_iff :
    QuantumAffine.RightNegative q m ↔ m = 0 ∨ ¬ IsOfFinOrder q ∧ IsRightNegative q m := by
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun hm => ⟨fun hq => ?_, hm, fun a L hL j hj => ?_⟩
    · obtain ⟨⟨i, a⟩, hia⟩ := Finsupp.ne_iff.1 hm
      obtain ⟨n, ⟨j, hj⟩, -, h0⟩ := h i a hia
      obtain ⟨k, hk, hqk⟩ := isOfFinOrder_iff_pow_eq_one.1 hq
      have := h0 j (n + k) (by omega)
      rw [pow_add, hqk, mul_one] at this
      exact hj.ne this
    · obtain ⟨n, ⟨i, hi⟩, hle, -⟩ := h j _ hj
      have hn : L + n ≤ L := hL.2 ⟨i, by
        rw [zpow_add, zpow_natCast, ← mul_assoc]
        exact hi.ne⟩
      obtain rfl : n = 0 := by omega
      exact lt_of_le_of_ne (by simpa using hle j) hj
  · rintro (rfl | ⟨hq, -, h⟩) i a hia
    · exact absurd rfl hia
    have hfin : {l : ℤ | ∃ i, m (i, a * q ^ l) ≠ 0}.Finite :=
      ((m.support.finite_toSet.image Prod.snd).preimage
        ((mul_right_injective a).comp (injective_zpow_iff_not_isOfFinOrder.2 hq)).injOn).subset
        fun l ⟨i, hi⟩ => ⟨_, Finsupp.mem_support_iff.2 hi, rfl⟩
    have h0 : (0 : ℤ) ∈ {l : ℤ | ∃ i, m (i, a * q ^ l) ≠ 0} := ⟨i, by simpa using hia⟩
    obtain ⟨L, hL, hmax⟩ := Set.exists_max_image _ id hfin ⟨0, h0⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hmax 0 h0)
    obtain ⟨j, hj⟩ := hL
    have hneg := h a n ⟨⟨j, hj⟩, hmax⟩
    simp only [zpow_natCast] at hj hneg
    refine ⟨n, ⟨j, hneg j hj⟩, fun k => ?_, fun k l hl => ?_⟩
    · by_cases hk : m (k, a * q ^ n) = 0
      · exact hk.le
      · exact (hneg k hk).le
    · by_contra hk
      have := hmax l ⟨k, by simpa using hk⟩
      simp only [id] at this
      omega

/-- **Right-negative monomials for generic `q`.**  If `q` has infinite order, then a monomial is
officially right-negative exactly when it is right-negative in the sense of the proofs and is not
`1`. -/
theorem isRightNegative_iff (hq : ¬ IsOfFinOrder q) :
    IsRightNegative q m ↔ m ≠ 0 ∧ QuantumAffine.RightNegative q m := by
  rw [rightNegative_iff]
  exact ⟨fun h => ⟨h.1, .inr ⟨hq, h⟩⟩, fun h => (h.2.resolve_left h.1).2⟩

end Published2.Links.QCharacter
