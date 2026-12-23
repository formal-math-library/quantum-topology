/-
Berge's table and the list of the lemmas on lattices.
-/
import Canon.Lemmas.Greene.BergeList
import Canon.FurtherTheorems.BergePair
import Mathlib.Tactic.Linarith

/-!
# From the list of the lattice lemmas to Berge's table

The list `Greene.IsBergeParameter`, to which the lattices lead, allows negative classes in the lines
of types VII and VIII, where only the class modulo `p` counts.  So each of its classes is congruent
to a class of the table `IsBergePair`.

## Main results

* `exists_isBergePair`: the class of the table.
-/

namespace FurtherTheorems.BergeKnots

/-- A number that is `±x` modulo `k²` is congruent to the product of `x` with a sign. -/
theorem exists_sign_modEq {p k x : ℤ} (h : k ^ 2 ∣ p - x ∨ k ^ 2 ∣ p + x) :
    ∃ ε : ℤˣ, p ≡ ε * x [ZMOD k ^ 2] := by
  rcases h with h | h
  · exact ⟨1, (Int.modEq_iff_dvd.2 (by simpa using h)).symm⟩
  · exact ⟨-1, (Int.modEq_iff_dvd.2 (by simpa using h)).symm⟩

/-- Every integer is congruent to a positive one. -/
theorem exists_pos_modEq {p : ℕ} (hp : 0 < p) (k : ℤ) : ∃ c : ℤ, 0 < c ∧ c ≡ k [ZMOD p] := by
  refine ⟨k + p * (|k| + 1), ?_, Int.modEq_iff_dvd.2 ⟨-(|k| + 1), by ring⟩⟩
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  nlinarith [neg_abs_le k, abs_nonneg k]

/-- **A class of the list is congruent to a class of the table.** -/
theorem exists_isBergePair {p : ℕ} {k : ℤ} (hp : 0 < p) (h : Greene.IsBergeParameter p k) :
    ∃ c : ℤ, c ≡ k [ZMOD p] ∧ IsBergePair p c := by
  obtain ⟨c, hc, hck⟩ := exists_pos_modEq hp k
  rcases h with ⟨i, -, hk, hik, h | h⟩ | ⟨i, hi, hk, hik, h | h⟩ |
      ⟨d, e, hk, hd, he, ⟨hde, h⟩ | ⟨hde, h⟩⟩ | ⟨d, e, hk, hd, ⟨hde, h⟩ | ⟨hde, h⟩⟩ |
      ⟨d, e, hk, hd, ho, ⟨hde, h⟩ | ⟨hde, h⟩⟩ | h | h | ⟨h, hk⟩ | ⟨h, hk⟩
  · exact ⟨k, rfl, .typeI i 1 hp hk (Int.isCoprime_iff_gcd_eq_one.1 hik) (by simpa using h)⟩
  · exact ⟨k, rfl, .typeI i (-1) hp hk (Int.isCoprime_iff_gcd_eq_one.1 hik)
      (by simpa [sub_eq_add_neg] using h)⟩
  · exact ⟨k, rfl, .typeII i 1 hi hk hik (by simpa using h)⟩
  · exact ⟨k, rfl, .typeII i (-1) hi hk hik (by simpa [sub_eq_add_neg] using h)⟩
  · obtain ⟨ε, h⟩ := exists_sign_modEq h
    exact ⟨k, rfl, .typeIIIa d ε hp hk ⟨e, hde⟩
      (by rwa [hde, Int.mul_ediv_cancel_left _ hd.ne']) h⟩
  · obtain ⟨ε, h⟩ := exists_sign_modEq h
    exact ⟨k, rfl, .typeIIIb d ε hp hk ⟨e, hde⟩
      (by rwa [hde, Int.mul_ediv_cancel_left _ hd.ne']) h⟩
  · obtain ⟨ε, h⟩ := exists_sign_modEq h
    exact ⟨k, rfl, .typeIVa d ε hp hk ⟨e, hde⟩ h⟩
  · obtain ⟨ε, h⟩ := exists_sign_modEq h
    exact ⟨k, rfl, .typeIVb d ε hp hk ⟨e, hde⟩ h⟩
  · obtain ⟨ε, h⟩ := exists_sign_modEq h
    exact ⟨k, rfl, .typeVa d ε hp hk ⟨e, hde⟩ ho h⟩
  · obtain ⟨ε, h⟩ := exists_sign_modEq h
    exact ⟨k, rfl, .typeVb d ε hp hk ⟨e, hde⟩ ho h⟩
  · exact ⟨c, hck, .typeVII hc (((((hck.pow 2).add hck).add_right 1)).trans
      (Int.modEq_zero_iff_dvd.2 h))⟩
  · exact ⟨c, hck, .typeVIII hc (((((hck.pow 2).sub hck).sub_right 1)).trans
      (Int.modEq_zero_iff_dvd.2 h))⟩
  · exact ⟨k, rfl, .typeIX h (Int.modEq_iff_dvd.2 hk).symm⟩
  · exact ⟨k, rfl, .typeX h (Int.modEq_iff_dvd.2 hk).symm⟩

end FurtherTheorems.BergeKnots
