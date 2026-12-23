/-
The Kauffman bracket and the first Reidemeister move.
-/
import Canon.Lemmas.LinkPoly.StateSumForm
import Canon.Lemmas.LinkPoly.BracketStateSum

/-!
# The Kauffman bracket of a diagram with a curl

Adding a positive curl to a diagram multiplies its Kauffman bracket by `-A ^ 3`, adding a negative
curl multiplies it by `-A ^ (-3)`.  Hence the first Reidemeister move changes the bracket by one
of these two factors.

## Main results

* `LinkPoly.kauffmanBracket_of_addsCurl_true`, `LinkPoly.kauffmanBracket_of_addsCurl_false`: the
  bracket of a diagram with a positive, or a negative, curl added.
* `LinkPoly.bracketAt_of_addsCurl_true`, `LinkPoly.bracketAt_of_addsCurl_false`: the same for the
  Kauffman state sum at a unit of a commutative ring.
* `LinkPoly.kauffmanBracket_of_isOmega1`: the effect of a first Reidemeister move.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **The bracket of a positive curl.**  Adding a positive curl to a diagram multiplies its
Kauffman bracket by `-A ^ 3`. -/
theorem kauffmanBracket_of_addsCurl_true {D D' : PD} (h : PD.AddsCurl true D D') :
    kauffmanBracket D' = -T 3 * kauffmanBracket D := by
  rw [kauffmanBracket_eq_stateSum, kauffmanBracket_eq_stateSum]
  exact stateSum_of_addsCurl_true h

/-- **The bracket of a negative curl.**  Adding a negative curl to a diagram multiplies its
Kauffman bracket by `-A ^ (-3)`. -/
theorem kauffmanBracket_of_addsCurl_false {D D' : PD} (h : PD.AddsCurl false D D') :
    kauffmanBracket D' = -T (-3) * kauffmanBracket D := by
  rw [kauffmanBracket_eq_stateSum, kauffmanBracket_eq_stateSum]
  exact stateSum_of_addsCurl_false h

/-- Adding a positive curl to a diagram multiplies its Kauffman state sum at a unit `A` of a
commutative ring by `-A ^ 3`. -/
theorem bracketAt_of_addsCurl_true {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    (h : PD.AddsCurl true D D') : bracketAt A D' = -(A : R) ^ 3 * bracketAt A D :=
  bracketSum_of_addsCurl_true A h

/-- Adding a negative curl to a diagram multiplies its Kauffman state sum at a unit `A` of a
commutative ring by `-A⁻¹ ^ 3`. -/
theorem bracketAt_of_addsCurl_false {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    (h : PD.AddsCurl false D D') :
    bracketAt A D' = -((A⁻¹ : Rˣ) : R) ^ 3 * bracketAt A D :=
  bracketSum_of_addsCurl_false A h

/-- **The bracket and the first Reidemeister move.**  If two diagrams differ by a first
Reidemeister move, the Kauffman bracket of one is `-A ^ 3` or `-A ^ (-3)` times that of the
other. -/
theorem kauffmanBracket_of_isOmega1 {D D' : PD} (h : D.IsOmega1 D') :
    kauffmanBracket D' = -T 3 * kauffmanBracket D ∨
      kauffmanBracket D' = -T (-3) * kauffmanBracket D := by
  have h1 : (-T (-3) : ℤ[T;T⁻¹]) * (-T 3) = 1 := by
    rw [neg_mul_neg, ← T_add]
    rfl
  have h2 : (-T 3 : ℤ[T;T⁻¹]) * (-T (-3)) = 1 := by
    rw [neg_mul_neg, ← T_add]
    rfl
  rcases h with ⟨p, hp⟩ | ⟨p, hp⟩
  · cases p
    · exact Or.inr (kauffmanBracket_of_addsCurl_false hp)
    · exact Or.inl (kauffmanBracket_of_addsCurl_true hp)
  · cases p
    · refine Or.inl ?_
      rw [kauffmanBracket_of_addsCurl_false hp, ← mul_assoc, h2, one_mul]
    · refine Or.inr ?_
      rw [kauffmanBracket_of_addsCurl_true hp, ← mul_assoc, h1, one_mul]

end LinkPoly
