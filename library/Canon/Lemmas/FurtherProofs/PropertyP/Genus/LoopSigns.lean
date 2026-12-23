/-
Words of a given length.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Words of a given length

## Main definition

* `FurtherProofs.PropertyP.wordsOf C n`: the words of length `n`.
-/

open Finset Function

namespace FurtherProofs.PropertyP

variable {C : Type*} [Fintype C]

/-- The words of length `n`. -/
def wordsOf (C : Type*) [Fintype C] (n : ℕ) : Finset (List C) :=
  univ.map ⟨fun w : Fin n → C => List.ofFn w, List.ofFn_injective⟩

@[simp] theorem mem_wordsOf {n : ℕ} {w : List C} : w ∈ wordsOf C n ↔ w.length = n := by
  simp only [wordsOf, mem_map, mem_univ, true_and, Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨w.get, List.ofFn_get w⟩

end FurtherProofs.PropertyP
