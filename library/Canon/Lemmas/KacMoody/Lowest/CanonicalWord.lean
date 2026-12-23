/-
The lowest degree of the 2-morphisms between the 1-morphisms `E_i ^ a F_i ^ b 1_λ`, and between
the 1-morphisms `F_i ^ b E_i ^ a 1_λ`, of the 2-category of Khovanov and Lauda, in terms of the
grading shifts of the divided powers.
-/
import Canon.Lemmas.KacMoody.Lowest.Canonical
import Canon.KacMoody.DividedPower

/-!
# The lowest 2-morphisms between the words of two products of divided powers

In the 2-category `U` of Khovanov and Lauda, let `u = (s, i)` and `v = (-s, i)` be the two letters
of a colour `i`, in either order, and let `λ` be a weight with `s ⟨h_i, λ⟩ ≤ b - a`. The lowest
degree of the 2-morphisms from the word `u ^ a v ^ b` at `λ` to a word `u ^ c v ^ d` with the same
weights (`KacMoody.U.isLowest_sorted`) is restated here for the 1-morphisms `KacMoody.U.word` of
the signed sequences with divided powers `[(s, i, a), (-s, i, b)]`, with the grading shifts
`KacMoody.divShift` of the products of divided powers `u ^ (a) v ^ (b)`:

* `KacMoody.U.isLowest_word_sorted`: the 2-endomorphisms of the word have the lowest degree
  twice the grading shift;
* `KacMoody.U.vanishBelow_word_sorted`, `KacMoody.U.vanishBelow_word_sorted_of_ne`: the
  2-morphisms between two such words vanish below the sum of the two grading shifts, and up to
  this sum when the two words are different.

The forms for `E_i ^ a F_i ^ b 1_λ` with `⟨h_i, λ⟩ ≤ b - a` (`KacMoody.U.isLowest_word_EF`,
`KacMoody.U.vanishBelow_word_EF`, `KacMoody.U.vanishBelow_word_EF_of_ne`) and for
`F_i ^ b E_i ^ a 1_λ` with `b - a ≤ ⟨h_i, λ⟩` (`KacMoody.U.isLowest_word_FE`,
`KacMoody.U.vanishBelow_word_FE`, `KacMoody.U.vanishBelow_word_FE_of_ne`) are the two signs.
These are the ranges in which the products of divided powers belong to Lusztig's canonical
basis. Everything here is a helper for proofs; no notion of the library is defined in this
file.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}

section Word

variable {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

include hα in
/-- Two signed sequences `[(s, i, a), (-s, i, b)]` and `[(s, i, c), (-s, i, d)]` of one colour
with the same weights have `a + d = b + c`. -/
theorem add_eq_add_of_wtDiv_eq (s : ℤˣ) (i : I) {a b c' d : ℕ} {lam mu : X}
    (hw : lam + QuantumGroup.Udot.wtDiv α [(s, i, a), (-s, i, b)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(s, i, c'), (-s, i, d)] = mu) : a + d = b + c' := by
  have hs : ((s : ℤˣ) : ℤ) * ((s : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with h1 | h1 <;> simp [h1]
  have h1 := congrArg (h i) (hw.trans hw'.symm)
  simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    map_add, map_zsmul, hα, C.cartan_diag, add_zero, smul_eq_mul, Units.val_neg] at h1
  have h2 : ((a : ℤ) + d - b - c') * ((s : ℤˣ) : ℤ) = 0 := by linarith
  have h3 : ((a : ℤ) + d - b - c') = 0 := by
    have := congrArg (· * ((s : ℤˣ) : ℤ)) h2
    simp only [mul_assoc, hs, mul_one, zero_mul] at this
    exact this
  omega

variable [Fact (IsBubbleCompatible α h Q c)]

include hQsymm ht in
/-- In `U`, let `u = (s, i)` and `v = (-s, i)` be the two letters of a colour `i`, in either
order. At a weight `λ` with `s ⟨h_i, λ⟩ ≤ b - a`, the 2-endomorphisms of the word `u ^ a v ^ b`
have the lowest degree `2 divShift`, twice the grading shift of the product of divided powers
`u ^ (a) v ^ (b)`. -/
theorem U.isLowest_word_sorted (s : ℤˣ) (i : I) (a b : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(s, i, a), (-s, i, b)] = mu)
    (hcan : ((s : ℤˣ) : ℤ) * h i lam ≤ (b : ℤ) - a) :
    U.IsLowest C hα hQ0 hQ (U.word k α h Q c [(s, i, a), (-s, i, b)] lam mu hw)
      (U.word k α h Q c [(s, i, a), (-s, i, b)] lam mu hw)
      (2 * divShift C [(s, i, a), (-s, i, b)]) := by
  have H := U.isLowest_sorted c C hα hQ0 hQ hQsymm ht s i (add_comm a b)
    (U.word k α h Q c [(s, i, a), (-s, i, b)] lam mu hw)
    (U.word k α h Q c [(s, i, a), (-s, i, b)] lam mu hw)
    (by simp [U.word, divHom, plainWord]) (by simp [U.word, divHom, plainWord]) hcan
  have e : 2 * divShift C [(s, i, a), (-s, i, b)] =
      (C.d i : ℤ) * (((a : ℤ) - a) ^ 2 +
        ((b : ℤ) - a - ((s : ℤˣ) : ℤ) * h i lam) * |(a : ℤ) - a| -
          (a.choose 2 + b.choose 2 + a.choose 2 + b.choose 2)) := by
    simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sub_self,
      abs_zero, mul_zero]
    ring
  rw [e]
  exact H

include hQsymm ht in
/-- In `U`, for the letters `u = (s, i)` and `v = (-s, i)` and a weight `λ` with
`s ⟨h_i, λ⟩ ≤ b - a`, the 2-morphisms from the word `u ^ a v ^ b` to a word `u ^ c v ^ d` with the
same weights vanish below `d_i ((c - a) ^ 2 + (b - a - s ⟨h_i, λ⟩) |c - a|)` plus the sum of the
grading shifts of `u ^ (a) v ^ (b)` and `u ^ (c) v ^ (d)`. -/
theorem U.vanishBelow_word_sorted_add (s : ℤˣ) (i : I) {a b c' d : ℕ} (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(s, i, a), (-s, i, b)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(s, i, c'), (-s, i, d)] = mu)
    (hcan : ((s : ℤˣ) : ℤ) * h i lam ≤ (b : ℤ) - a) :
    U.VanishBelow C hα hQ0 hQ (U.word k α h Q c [(s, i, a), (-s, i, b)] lam mu hw)
      (U.word k α h Q c [(s, i, c'), (-s, i, d)] lam mu hw')
      (divShift C [(s, i, a), (-s, i, b)] + divShift C [(s, i, c'), (-s, i, d)] +
        (C.d i : ℤ) * (((c' : ℤ) - a) ^ 2 +
          ((b : ℤ) - a - ((s : ℤˣ) : ℤ) * h i lam) * |(c' : ℤ) - a|)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have H := (U.isLowest_sorted c C hα hQ0 hQ hQsymm ht s i
    (add_eq_add_of_wtDiv_eq C hα s i hw hw')
    (U.word k α h Q c [(s, i, a), (-s, i, b)] lam mu hw)
    (U.word k α h Q c [(s, i, c'), (-s, i, d)] lam mu hw')
    (by simp [U.word, divHom, plainWord]) (by simp [U.word, divHom, plainWord]) hcan).1
  refine H.mono (le_of_eq ?_)
  simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change _ = (C.d i : ℤ) * (((c' : ℤ) - a) ^ 2 +
    ((b : ℤ) - a - ((s : ℤˣ) : ℤ) * h i lam) * |(c' : ℤ) - a| -
      (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2))
  ring

include hQsymm ht in
/-- In `U`, for the letters `u = (s, i)` and `v = (-s, i)` and a weight `λ` with
`s ⟨h_i, λ⟩ ≤ b - a`, the 2-morphisms from the word `u ^ a v ^ b` to a word `u ^ c v ^ d` with the
same weights vanish below the sum of the grading shifts of `u ^ (a) v ^ (b)` and
`u ^ (c) v ^ (d)`. -/
theorem U.vanishBelow_word_sorted (s : ℤˣ) (i : I) {a b c' d : ℕ} (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(s, i, a), (-s, i, b)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(s, i, c'), (-s, i, d)] = mu)
    (hcan : ((s : ℤˣ) : ℤ) * h i lam ≤ (b : ℤ) - a) :
    U.VanishBelow C hα hQ0 hQ (U.word k α h Q c [(s, i, a), (-s, i, b)] lam mu hw)
      (U.word k α h Q c [(s, i, c'), (-s, i, d)] lam mu hw')
      (divShift C [(s, i, a), (-s, i, b)] + divShift C [(s, i, c'), (-s, i, d)]) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hd : 0 < (C.d i : ℤ) := by exact_mod_cast C.d_pos i
  refine (U.vanishBelow_word_sorted_add c C hα hQ0 hQ hQsymm ht s i lam mu hw hw' hcan).mono ?_
  have h1 : 0 ≤ ((b : ℤ) - a - ((s : ℤˣ) : ℤ) * h i lam) * |(c' : ℤ) - a| :=
    mul_nonneg (by linarith) (abs_nonneg _)
  nlinarith [sq_nonneg ((c' : ℤ) - a)]

include hQsymm ht in
/-- In `U`, for the letters `u = (s, i)` and `v = (-s, i)` and a weight `λ` with
`s ⟨h_i, λ⟩ ≤ b - a`, the 2-morphisms from the word `u ^ a v ^ b` to a word `u ^ c v ^ d` with the
same weights and `c ≠ a` vanish up to the sum of the grading shifts of `u ^ (a) v ^ (b)` and
`u ^ (c) v ^ (d)`. -/
theorem U.vanishBelow_word_sorted_of_ne (s : ℤˣ) (i : I) {a b c' d : ℕ} (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(s, i, a), (-s, i, b)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(s, i, c'), (-s, i, d)] = mu)
    (hcan : ((s : ℤˣ) : ℤ) * h i lam ≤ (b : ℤ) - a) (hne : a ≠ c') :
    U.VanishBelow C hα hQ0 hQ (U.word k α h Q c [(s, i, a), (-s, i, b)] lam mu hw)
      (U.word k α h Q c [(s, i, c'), (-s, i, d)] lam mu hw')
      (divShift C [(s, i, a), (-s, i, b)] + divShift C [(s, i, c'), (-s, i, d)] + 1) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hd : 1 ≤ (C.d i : ℤ) := by exact_mod_cast C.d_pos i
  refine (U.vanishBelow_word_sorted_add c C hα hQ0 hQ hQsymm ht s i lam mu hw hw' hcan).mono ?_
  have h1 : 0 ≤ ((b : ℤ) - a - ((s : ℤˣ) : ℤ) * h i lam) * |(c' : ℤ) - a| :=
    mul_nonneg (by linarith) (abs_nonneg _)
  have h2 : 1 ≤ ((c' : ℤ) - a) ^ 2 := by
    have h3 : (c' : ℤ) - a ≠ 0 := by omega
    have h4 := sq_pos_of_ne_zero h3
    omega
  nlinarith

include hQsymm ht in
/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ ≤ b - a`, the 2-endomorphisms of
`E_i ^ a F_i ^ b 1_λ` have the lowest degree `2 divShift`, twice the grading shift of
`E_i ^ (a) F_i ^ (b) 1_λ`. -/
theorem U.isLowest_word_EF (i : I) (a b : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, a), (-1, i, b)] = mu)
    (hcan : h i lam ≤ (b : ℤ) - a) :
    U.IsLowest C hα hQ0 hQ (U.word k α h Q c [(1, i, a), (-1, i, b)] lam mu hw)
      (U.word k α h Q c [(1, i, a), (-1, i, b)] lam mu hw)
      (2 * divShift C [(1, i, a), (-1, i, b)]) :=
  U.isLowest_word_sorted c C hα hQ0 hQ hQsymm ht 1 i a b lam mu hw
    (by rw [Units.val_one, one_mul]; exact hcan)

include hQsymm ht in
/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ ≤ b - a`, the 2-morphisms from
`E_i ^ a F_i ^ b 1_λ` to `E_i ^ c F_i ^ d 1_λ` vanish below the sum of the grading shifts of
`E_i ^ (a) F_i ^ (b) 1_λ` and `E_i ^ (c) F_i ^ (d) 1_λ`. -/
theorem U.vanishBelow_word_EF (i : I) {a b c' d : ℕ} (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, a), (-1, i, b)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, c'), (-1, i, d)] = mu)
    (hcan : h i lam ≤ (b : ℤ) - a) :
    U.VanishBelow C hα hQ0 hQ (U.word k α h Q c [(1, i, a), (-1, i, b)] lam mu hw)
      (U.word k α h Q c [(1, i, c'), (-1, i, d)] lam mu hw')
      (divShift C [(1, i, a), (-1, i, b)] + divShift C [(1, i, c'), (-1, i, d)]) :=
  U.vanishBelow_word_sorted c C hα hQ0 hQ hQsymm ht 1 i lam mu hw hw'
    (by rw [Units.val_one, one_mul]; exact hcan)

include hQsymm ht in
/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ ≤ b - a`, the 2-morphisms from
`E_i ^ a F_i ^ b 1_λ` to `E_i ^ c F_i ^ d 1_λ` with `c ≠ a` vanish up to the sum of the grading
shifts of `E_i ^ (a) F_i ^ (b) 1_λ` and `E_i ^ (c) F_i ^ (d) 1_λ`. -/
theorem U.vanishBelow_word_EF_of_ne (i : I) {a b c' d : ℕ} (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, a), (-1, i, b)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, c'), (-1, i, d)] = mu)
    (hcan : h i lam ≤ (b : ℤ) - a) (hne : a ≠ c') :
    U.VanishBelow C hα hQ0 hQ (U.word k α h Q c [(1, i, a), (-1, i, b)] lam mu hw)
      (U.word k α h Q c [(1, i, c'), (-1, i, d)] lam mu hw')
      (divShift C [(1, i, a), (-1, i, b)] + divShift C [(1, i, c'), (-1, i, d)] + 1) :=
  U.vanishBelow_word_sorted_of_ne c C hα hQ0 hQ hQsymm ht 1 i lam mu hw hw'
    (by rw [Units.val_one, one_mul]; exact hcan) hne

include hQsymm ht in
/-- In `U`, at a weight `λ` with `b - a ≤ ⟨h_i, λ⟩`, the 2-endomorphisms of
`F_i ^ b E_i ^ a 1_λ` have the lowest degree `2 divShift`, twice the grading shift of
`F_i ^ (b) E_i ^ (a) 1_λ`. -/
theorem U.isLowest_word_FE (i : I) (a b : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, b), (1, i, a)] = mu)
    (hcan : (b : ℤ) - a ≤ h i lam) :
    U.IsLowest C hα hQ0 hQ (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
      (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
      (2 * divShift C [(-1, i, b), (1, i, a)]) := by
  have H := U.isLowest_word_sorted c C hα hQ0 hQ hQsymm ht (-1) i b a lam mu
    (by rw [neg_neg]; exact hw) (by rw [Units.val_neg, Units.val_one]; linarith)
  simpa only [neg_neg] using H

include hQsymm ht in
/-- In `U`, at a weight `λ` with `b - a ≤ ⟨h_i, λ⟩`, the 2-morphisms from
`F_i ^ b E_i ^ a 1_λ` to `F_i ^ d E_i ^ c 1_λ` vanish below the sum of the grading shifts of
`F_i ^ (b) E_i ^ (a) 1_λ` and `F_i ^ (d) E_i ^ (c) 1_λ`. -/
theorem U.vanishBelow_word_FE (i : I) {a b c' d : ℕ} (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, b), (1, i, a)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(-1, i, d), (1, i, c')] = mu)
    (hcan : (b : ℤ) - a ≤ h i lam) :
    U.VanishBelow C hα hQ0 hQ (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
      (U.word k α h Q c [(-1, i, d), (1, i, c')] lam mu hw')
      (divShift C [(-1, i, b), (1, i, a)] + divShift C [(-1, i, d), (1, i, c')]) := by
  have H := U.vanishBelow_word_sorted c C hα hQ0 hQ hQsymm ht (-1) i lam mu
    (a := b) (b := a) (c' := d) (d := c') (by rw [neg_neg]; exact hw)
    (by rw [neg_neg]; exact hw') (by rw [Units.val_neg, Units.val_one]; linarith)
  simpa only [neg_neg] using H

include hQsymm ht in
/-- In `U`, at a weight `λ` with `b - a ≤ ⟨h_i, λ⟩`, the 2-morphisms from
`F_i ^ b E_i ^ a 1_λ` to `F_i ^ d E_i ^ c 1_λ` with `c ≠ a` vanish up to the sum of the grading
shifts of `F_i ^ (b) E_i ^ (a) 1_λ` and `F_i ^ (d) E_i ^ (c) 1_λ`. -/
theorem U.vanishBelow_word_FE_of_ne (i : I) {a b c' d : ℕ} (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, b), (1, i, a)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(-1, i, d), (1, i, c')] = mu)
    (hcan : (b : ℤ) - a ≤ h i lam) (hne : a ≠ c') :
    U.VanishBelow C hα hQ0 hQ (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
      (U.word k α h Q c [(-1, i, d), (1, i, c')] lam mu hw')
      (divShift C [(-1, i, b), (1, i, a)] + divShift C [(-1, i, d), (1, i, c')] + 1) := by
  have hw₁ : lam + QuantumGroup.Udot.wtDiv α [(-1, i, b), (- -1, i, a)] = mu := by
    rw [neg_neg]; exact hw
  have hw₂ : lam + QuantumGroup.Udot.wtDiv α [(-1, i, d), (- -1, i, c')] = mu := by
    rw [neg_neg]; exact hw'
  have hp := add_eq_add_of_wtDiv_eq C hα (-1) i hw₁ hw₂
  have H := U.vanishBelow_word_sorted_of_ne c C hα hQ0 hQ hQsymm ht (-1) i lam mu hw₁ hw₂
    (by rw [Units.val_neg, Units.val_one]; linarith) (by omega)
  simpa only [neg_neg] using H

end Word

end KacMoody
