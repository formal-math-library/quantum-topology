import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Mathlib.Data.List.Iterate

/-!
# Images of the boundary walks of a fat graph

## Main results

* `Published2.FatGraphMoves.isChain_flatMap_iterate`: a local condition for the images of the
  stretches of all boundary walks to be chains of a relation.
-/

namespace Published2.FatGraphMoves

variable {L K : Type*}

/-- Let every link `i` have a list `g i`, and let `s` be a permutation of the links.  The
concatenated lists of `i`, `s i`, `s (s i)`, … are chains of the relation `R` if there is a first
element `h i` of the concatenation from `i` on for which the list of each link, followed by the
first element after it, is a chain with the right first element. -/
theorem isChain_flatMap_iterate {g : L → List K} {s : L → L} {R : K → K → Prop} (h : L → K)
    (hg : ∀ i, (g i ++ [h (s i)]).head? = some (h i) ∧ (g i ++ [h (s i)]).IsChain R) (i : L) (n : ℕ) :
    ((List.iterate s i n).flatMap g).IsChain R := by
  have key : ∀ n i, ((List.iterate s i n).flatMap g ++ [h (s^[n] i)]).head? = some (h i) ∧
      ((List.iterate s i n).flatMap g ++ [h (s^[n] i)]).IsChain R := by
    intro n
    induction n with
    | zero => exact fun i => ⟨rfl, .singleton _⟩
    | succ n ih =>
      intro i
      obtain ⟨h1, h2⟩ := ih (s i)
      obtain ⟨h3, h4⟩ := hg i
      rw [List.iterate, List.flatMap_cons, List.append_assoc, Function.iterate_succ_apply]
      refine ⟨?_, ?_⟩
      · cases hi : g i with
        | nil =>
          rw [hi] at h3
          rw [List.nil_append, h1]
          exact h3
        | cons k p =>
          rw [hi] at h3
          exact h3
      · rw [List.isChain_append] at h4 ⊢
        refine ⟨h4.1, h2, fun x hx y hy => h4.2.2 x hx y ?_⟩
        rwa [h1] at hy
  exact (List.isChain_append.1 (key n i).2).1

end Published2.FatGraphMoves
