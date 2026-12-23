/-
Quantum numbers with exponents modulo the order of the root of unity.
-/
import Canon.Lemmas.HenningsSmall.RootExponential
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Quantum numbers at a root of unity

For `q^ℓ = 1` the quantum integer `[n]` at `q` depends on `n` modulo `ℓ` only.  The function
`HenningsSmall.quantumNumber` on the residues modulo `ℓ` is this function of `n`.

## Main statements

* `Published2.Links.QuantumInteger.quantumNumber_intCast`
-/

namespace Published2.Links.QuantumInteger

/-- **Quantum numbers agree**: if `q^ℓ = 1` and `q² ≠ 1`, then `HenningsSmall.quantumNumber` takes
the residue of each integer `n` modulo `ℓ` to the official quantum integer `[n]` at `q`. -/
theorem quantumNumber_intCast {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]
    (hq : (q : k) ^ ℓ = 1) (hq2 : (q : k) ^ 2 ≠ 1) (n : ℤ) :
    HenningsSmall.quantumNumber q (n : ZMod ℓ) = QuantumGroup.qInt q n := by
  have h0 : (q : k) - (q : k)⁻¹ ≠ 0 := fun h => hq2 <| by
    rw [sq]
    nth_rw 1 [sub_eq_zero.1 h]
    exact inv_mul_cancel₀ q.ne_zero
  have hn (m : ℤ) : HenningsSmall.rootExp q (m : ZMod ℓ) = (q : k) ^ m := by
    obtain ⟨a, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [Int.cast_natCast, HenningsSmall.rootExp_natCast hq, zpow_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, HenningsSmall.rootExp_neg hq,
        HenningsSmall.rootExp_natCast hq, zpow_neg, zpow_natCast]
  rw [HenningsSmall.quantumNumber, ← Int.cast_neg, hn, hn, QuantumGroup.qInt_eq_div q h0]

end Published2.Links.QuantumInteger
