/-
The words for singular braids, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Braid.SingularWord
import Canon.Published2.SingularBraidWord

/-!
# Words for singular braids

The letters of the words of `Canon.SingularWord m` are pairs of a place and a kind: positive
crossing, negative crossing or double point.  They are the generators of the singular braid monoid
on `m` strands, so that the words are those of `Published2.SingularBraid.Word m`, for every `m`.
Words put one after the other correspond to products, and a word represents the same singular braid
in both senses.

## Main definitions and results

* `Published2.Links.Braid.singularWordEquiv`: the correspondence between the words.
* `Published2.Links.Braid.singularWordEquiv_append`: it respects concatenation.
* `Published2.Links.Braid.toMonoid_singularWordEquiv`: it respects the singular braids represented.
-/

namespace Published2.Links.Braid

variable {m : ℕ}

/-- The letters are the generators of the singular braid monoid. -/
def singularLetterEquiv (m : ℕ) : Fin (m - 1) × Option Bool ≃ SingularBraid.Generator m where
  toFun
    | (i, some true) => .positive i
    | (i, some false) => .negative i
    | (i, none) => .double i
  invFun
    | .positive i => (i, some true)
    | .negative i => (i, some false)
    | .double i => (i, none)
  left_inv := by rintro ⟨i, _ | _ | _⟩ <;> rfl
  right_inv := by rintro (i | i | i) <;> rfl

/-- **Words for singular braids.**  The words of the proofs correspond to the official words, letter
by letter, for every number of strands. -/
def singularWordEquiv (m : ℕ) : Canon.SingularWord m ≃ SingularBraid.Word m :=
  (Equiv.listEquivOfEquiv (singularLetterEquiv m)).trans FreeMonoid.ofList

/-- Words put one after the other correspond to the product of the words. -/
theorem singularWordEquiv_append (u w : Canon.SingularWord m) :
    singularWordEquiv m (u ++ w) = singularWordEquiv m u * singularWordEquiv m w :=
  List.map_append

/-- Corresponding words represent the same singular braid. -/
theorem toMonoid_singularWordEquiv (w : Canon.SingularWord m) :
    SingularBraid.Word.toMonoid m (singularWordEquiv m w) = singularBraid w := by
  induction w with
  | nil => exact map_one _
  | cons l w ih =>
    rw [← List.singleton_append, singularWordEquiv_append, map_mul, ih, singularBraid_append]
    congr 1
    obtain ⟨i, _ | _ | _⟩ := l <;>
      exact (FreeMonoid.lift_eval_of _ _).trans (mul_one _).symm

end Published2.Links.Braid
