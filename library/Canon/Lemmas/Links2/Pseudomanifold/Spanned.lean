/-
Decidability for the boundary of a finite simplicial complex.
-/
import Canon.Published2.Pseudomanifold.Boundary
import Mathlib.Data.Fintype.Powerset

/-!
# The boundary of a finite simplicial complex can be computed

* `Published2.Pseudomanifold.spannedBy T`: the simplicial complex spanned by a finite set `T` of
  simplices.
* Membership in it and in its boundary is decidable.
-/

namespace Published2.Pseudomanifold

/-- The simplicial complex spanned by a finite set of simplices. -/
def spannedBy {V : Type*} (T : Finset (Finset V)) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ t ∈ T, s ⊆ t}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hrs hr =>
    ⟨hr, hs.2.imp fun _ ht => ⟨ht.1, hrs.trans ht.2⟩⟩⟩

instance {V : Type*} [DecidableEq V] (T : Finset (Finset V)) (s : Finset V) :
    Decidable (s ∈ spannedBy T) :=
  inferInstanceAs (Decidable (s.Nonempty ∧ ∃ t ∈ T, s ⊆ t))

instance {V : Type*} [DecidableEq V] [Fintype V] (T : Finset (Finset V)) (n : ℕ) (s : Finset V) :
    Decidable (s ∈ boundary (spannedBy T) n) :=
  inferInstanceAs (Decidable (s.Nonempty ∧ ∃ t, t ∈ spannedBy T ∧ s ⊆ t ∧ t.card = n ∧
    ∃ u, (u ∈ spannedBy T ∧ t ⊆ u ∧ u.card = n + 1) ∧
      ∀ w, (w ∈ spannedBy T ∧ t ⊆ w ∧ w.card = n + 1) → w = u))

end Published2.Pseudomanifold
