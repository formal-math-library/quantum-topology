/-
The moves on the words of the handlebodies of a Heegaard splitting.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Pair
import Canon.Published2.Casson.Words

/-!
# Moves on the words of handlebodies

The proofs about Casson's invariant describe a handlebody of a marked Heegaard splitting by one
family of words, indexed by the handles and two letters, where the official definitions have the two
families `α` and `β`.  The moves on these words are the same.

## Main results

* `Published2.Links.CassonWords.stabiliseLeft_eq`, `Published2.Links.CassonWords.stabiliseRight_eq`
* `Published2.Links.CassonWords.twistRight_eq`
-/

open Canon.CassonHeegaard

namespace Published2.Links.CassonWords

variable {g : ℕ} (w : Fin g × Fin 2 → FreeGroup (Fin g))

/-- **Stabilisation.**  The words of the first handlebody after a stabilisation are the official
ones. -/
theorem stabiliseLeft_eq (i : Fin (g + 1)) :
    stabiliseLeft w (i, 0) =
        (Published2.Casson.stabilise (fun i => w (i, 0)) fun i => w (i, 1)).1 i ∧
      stabiliseLeft w (i, 1) =
        (Published2.Casson.stabilise (fun i => w (i, 0)) fun i => w (i, 1)).2 i := by
  induction i using Fin.lastCases <;> simp [stabiliseLeft, Published2.Casson.stabilise]

/-- For the second handlebody the two new curves change their roles. -/
theorem stabiliseRight_eq (i : Fin (g + 1)) :
    stabiliseRight w (i, 1) =
        (Published2.Casson.stabilise (fun i => w (i, 1)) fun i => w (i, 0)).1 i ∧
      stabiliseRight w (i, 0) =
        (Published2.Casson.stabilise (fun i => w (i, 1)) fun i => w (i, 0)).2 i := by
  induction i using Fin.lastCases <;> simp [stabiliseRight, Published2.Casson.stabilise]

/-- **Twists.**  The words after `k` twists about the curve around the first handle are the official
ones for a separating curve of genus one. -/
theorem twistRight_eq (k : ℤ) (i : Fin g) :
    twistRight k w (i, 0) =
        (Published2.Casson.separatingTwist 1 k (fun i => w (i, 0)) fun i => w (i, 1)).1 i ∧
      twistRight k w (i, 1) =
        (Published2.Casson.separatingTwist 1 k (fun i => w (i, 0)) fun i => w (i, 1)).2 i := by
  obtain _ | g := g
  · exact i.elim0
  induction i using Fin.cases <;>
    simp [twistRight, Published2.Casson.separatingTwist, SurfaceGroup.separatingWord,
      SurfaceGroup.handleWord, List.finRange_succ]

end Published2.Links.CassonWords
