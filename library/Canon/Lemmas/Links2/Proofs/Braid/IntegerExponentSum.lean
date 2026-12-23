import Canon.Lemmas.Homfly.SymmetricColoured.WritheScaling

/-!
# The exponent sum of a braid as an integer

`Homfly.SymColour.braidExp β` is the integer of the official exponent sum
`Braid.BraidGroup.exponentSum`, which is written multiplicatively.  On the braid of a word it is the
number of generators minus the number of inverses of generators in the word.

## Main results

* `Published2.Links.Braid.ofAdd_braidExp`: the agreement for every braid.
* `Published2.Links.Braid.braidExp_mk`: the value on a word.
-/

open Braid Homfly.SymColour

namespace Published2.Links.Braid

/-- **The integer exponent sum is the official exponent sum**, for every braid. -/
theorem ofAdd_braidExp {n : ℕ} (β : BraidGroup n) :
    Multiplicative.ofAdd (braidExp β) = BraidGroup.exponentSum n β :=
  rfl

/-- On the braid of a word the integer exponent sum counts the generators with the sign `1` and
their inverses with the sign `-1`. -/
theorem braidExp_mk {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    braidExp (BraidGroup.mk n (FreeGroup.mk w)) =
      (w.map fun l => if l.2 then (1 : ℤ) else -1).sum := by
  induction w with
  | nil => exact braidExp_one
  | cons l w ih =>
    have h : FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := rfl
    rw [h, map_mul, braidExp_mul, ih, List.map_cons, List.sum_cons]
    congr 1
    obtain ⟨i, b⟩ := l
    cases b
    · exact (braidExp_inv (BraidGroup.σ i)).trans (by rw [braidExp_σ]; rfl)
    · exact braidExp_σ i

end Published2.Links.Braid
