import Canon.Lemmas.LMOV.Congruence.ThetaHooks
import Canon.Published2.YoungDiagram.Hook

/-!
# The families of hooks of the proofs

The proof of the congruences for coloured invariants uses families of Young diagrams with listed
properties.  There is one such family for every number of cells, that of the hooks.

## Main result

* `Published2.Links.YoungDiagram.isHookFamily_iff`
-/

open LMOV.Congruence

namespace Published2.Links.YoungDiagram

/-- A family of `n` Young diagrams is a hook family in the sense of the proofs exactly when its
member with number `j` is the hook with `n` cells and a leg of `j` cells, for every `j < n`. -/
theorem isHookFamily_iff {n : ℕ} (H : Fin n → YoungDiagram) :
    IsHookFamily n H ↔ ∀ j : Fin n, H j = Published2.YoungDiagram.hook (n - 1 - j) j := by
  have key {H : Fin n → YoungDiagram} (h : IsHookFamily n H) (j : Fin n) :
      H j = Published2.YoungDiagram.hook (n - 1 - j) j := by
    ext ⟨i, k⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_of_hook (h.card j) (h.hookLength_eq j) (h.colLen_eq j)]
    simp only [Published2.YoungDiagram.hook, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    split_ifs <;> omega
  refine ⟨key, fun h => ?_⟩
  obtain ⟨H', hH'⟩ := exists_isHookFamily n
  rwa [funext fun j => (h j).trans (key hH' j).symm]

end Published2.Links.YoungDiagram
