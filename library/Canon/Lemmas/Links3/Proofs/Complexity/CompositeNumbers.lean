import Canon.Lemmas.Complexity.Words
import Canon.Other.Proofs.Lemmas.Complexity.Composite
import Canon.Published3.Complexity.CompositeLanguage

/-!
# The language of composite numbers

`Canon.Complexity.compositeStrings` has all words over `{0, 1}` whose value is composite, also those
with superfluous zeros at the high end. The official language has the binary numerals alone, which
have no superfluous zeros. So the two languages have the same numerals, and a word lies in the first
one exactly when the numeral of its value lies in the second one.

## Main results

* `Published3.Links.CompositeNumbers.mem_compositeLanguage_iff`
* `Published3.Links.CompositeNumbers.mem_compositeStrings_iff`
* `Published3.Links.CompositeNumbers.compositeStrings_ne`
-/

open Canon.Complexity

namespace Published3.Links.CompositeNumbers

/-- The value of the numeral of a number is the number. -/
theorem binaryValue_bits (n : ℕ) : binaryValue n.bits = n := by
  rw [← Computability.encodeNat_eq_bits, binaryValue_encodeNat]

/-- **The official language of composite numbers** consists of the words in the language of the
proof that have no superfluous zeros, that is, of the numerals in it. -/
theorem mem_compositeLanguage_iff (x : List Bool) :
    x ∈ compositeLanguage ↔ x ∈ compositeStrings ∧ x ∈ Set.range Nat.bits := by
  constructor
  · rintro ⟨n, ⟨a, b, ha, hb, h⟩, rfl⟩
    exact ⟨⟨a, b, ha, hb, h.trans (binaryValue_bits n).symm⟩, n, rfl⟩
  · rintro ⟨⟨a, b, ha, hb, h⟩, n, rfl⟩
    exact ⟨n, ⟨a, b, ha, hb, h.trans (binaryValue_bits n)⟩, rfl⟩

/-- A word is in the language of the proof if and only if the numeral of its value is in the
official one. -/
theorem mem_compositeStrings_iff (x : List Bool) :
    x ∈ compositeStrings ↔ Nat.bits (binaryValue x) ∈ compositeLanguage := by
  rw [mem_compositeLanguage_iff, and_iff_left (Set.mem_range_self _)]
  change (∃ a b, _ ∧ _ ∧ _ = _) ↔ ∃ a b, _ ∧ _ ∧ _ = binaryValue _
  rw [binaryValue_bits]

/-- The two languages differ: the word `0010`, the numeral of four with a superfluous zero, is only
in the language of the proof. -/
theorem compositeStrings_ne : compositeStrings ≠ compositeLanguage := by
  intro h
  have h4 : [false, false, true, false] ∈ compositeStrings := ⟨2, 2, le_rfl, le_rfl, rfl⟩
  obtain ⟨n, hn⟩ := ((mem_compositeLanguage_iff _).1 (h ▸ h4)).2
  obtain rfl : n = 4 := by rw [← binaryValue_bits n, hn]; rfl
  exact absurd (congrArg List.length hn) (by decide)

end Published3.Links.CompositeNumbers
