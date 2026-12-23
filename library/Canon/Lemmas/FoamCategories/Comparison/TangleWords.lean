/-
The words of a diagram cut into pieces.
-/
import Canon.Lemmas.FoamCategories.Invariance.PathComplex
import Canon.FoamCategories.ColouredHomology

/-!
# Words of concatenated sequences of layers

* `FoamCat.IsTanglePath.append`: sequences of layers with a common word compose.
* `FoamCat.IsTanglePath.replace`: a part can be replaced by one with the same words.
* `FoamCat.ColouredKR.wordAt_append_left`, `FoamCat.ColouredKR.wordAt_append_right`: the words of
  a concatenated sequence.
-/

namespace FoamCat

open Diagram.Layered

variable {n : ℕ}

namespace IsTanglePath

/-- Sequences of layers with a common word compose. -/
theorem append : ∀ {A A' : List (LinkLayer n)} {u w v : List (Strand n)},
    IsTanglePath u A w → IsTanglePath w A' v → IsTanglePath u (A ++ A') v
  | [], _, _, _, _, h, h' => by
    obtain rfl := h
    exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, append h.2 h'⟩

/-- A part of a sequence of layers can be replaced by one with the same words. -/
theorem replace {A M M' C : List (LinkLayer n)} {u v : List (Strand n)}
    (h : IsTanglePath u (A ++ M ++ C) v)
    (hM : ∀ w w', IsTanglePath w M w' → IsTanglePath w M' w') :
    IsTanglePath u (A ++ M' ++ C) v := by
  obtain ⟨w', hAM, hC⟩ := exists_of_append h
  obtain ⟨w, hA, hM'⟩ := exists_of_append hAM
  exact (hA.append (hM w w' hM')).append hC

end IsTanglePath

namespace ColouredKR

/-- The word after all layers is the target. -/
theorem wordAt_length : ∀ {ls : List (LinkLayer n)} {u v : List (Strand n)},
    IsTanglePath u ls v → wordAt u ls ls.length = v
  | [], u, v, h => by rw [List.length_nil, wordAt]; exact h
  | _ :: _, _, _, h => by
    rw [List.length_cons, wordAt]
    exact wordAt_length h.2

/-- The words of a concatenated sequence before the cut. -/
theorem wordAt_append_left : ∀ (u : List (Strand n)) (A A' : List (LinkLayer n)) (i : ℕ),
    i ≤ A.length → wordAt u (A ++ A') i = wordAt u A i
  | u, A, A', 0, _ => by rw [wordAt, wordAt]
  | u, [], A', i + 1, h => absurd h (by simp)
  | u, l :: A, A', i + 1, h => by
    rw [List.cons_append, wordAt, wordAt]
    exact wordAt_append_left _ A A' i (by simpa using h)

/-- The words of a concatenated sequence after the cut. -/
theorem wordAt_append_right : ∀ (u : List (Strand n)) (A A' : List (LinkLayer n)) (i : ℕ),
    wordAt u (A ++ A') (A.length + i) = wordAt (wordAt u A A.length) A' i
  | u, [], A', i => by simp only [List.nil_append, List.length_nil, Nat.zero_add, wordAt]
  | u, l :: A, A', i => by
    rw [List.cons_append, List.length_cons, show A.length + 1 + i = A.length + i + 1 by omega,
      wordAt, wordAt]
    exact wordAt_append_right _ A A' i

end ColouredKR

end FoamCat
