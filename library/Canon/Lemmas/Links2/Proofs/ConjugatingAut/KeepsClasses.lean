/-
Automorphisms that send each generator to a conjugate, in two versions.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.CyclicSpelling
import Canon.Published2.GroupTheory.ConjugatingAut

/-!
# Automorphisms that send each generator to a conjugate

The proofs about spellings have their own name for the basis-conjugating automorphisms of a free
group.

## Main result

* `Published2.Links.ConjugatingAut.keepsClasses_iff`
-/

namespace Published2.Links.ConjugatingAut

/-- An automorphism of a free group keeps the classes of the letters exactly when it is a
basis-conjugating automorphism. -/
theorem keepsClasses_iff {α : Type*} (σ : MulAut (FreeGroup α)) :
    FreeGroup.KeepsClasses σ ↔ σ ∈ Published2.ConjugatingAut.basisConjugating α :=
  forall_congr' fun _ => isConj_comm

end Published2.Links.ConjugatingAut
