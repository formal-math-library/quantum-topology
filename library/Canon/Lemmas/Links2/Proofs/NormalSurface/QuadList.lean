import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscList
import Canon.NormalSurfaces.Counting

/-!
# One kind of square in each tetrahedron, as a check on lists

The check `NormalSurfaces.Haken.isQuadList ts l` reads seven numbers for each member of the list
`ts` of tetrahedra from the list `l`. It is the official condition
`NormalSurfaces.HasOneSquareType` on these numbers, for all lists.

## Main results

* `Published2.Links.NormalSurface.isQuadList_iff_hasOneSquareType`
* `Published2.Links.NormalSurface.hasOneSquareType_iff_isQuadList`
-/

open NormalSurface NormalSurfaces NormalSurfaces.Haken

namespace Published2.Links.NormalSurface

/-- **The check of the squares.** For all lists `ts` and `l` the check `isQuadList ts l` succeeds
exactly when the vector that it reads, the entry `7 * i + j` of `l` for the disc type `j` of the
tetrahedron `i`, has at most one nonzero square type in each tetrahedron. -/
theorem isQuadList_iff_hasOneSquareType (ts : List (List ℕ)) (l : List ℕ) :
    isQuadList ts l = true ↔
      HasOneSquareType fun p : Fin ts.length × Fin 7 => discEntry l p.1 p.2 := by
  simp only [isQuadList, allBelow_iff, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h t j k hj hk hj0 hk0
    have := h t t.isLt (j - 4) (by omega) (k - 4) (by omega)
    rw [show 4 + ((j : ℕ) - 4) = j by omega, show 4 + ((k : ℕ) - 4) = k by omega] at this
    rcases this with e | e | e
    · exact Fin.ext (by omega)
    · exact absurd e hj0
    · exact absurd e hk0
  · intro h i hi j hj k hk
    by_contra! hne
    have := h ⟨i, hi⟩ ⟨4 + j, by omega⟩ ⟨4 + k, by omega⟩ (by simp) (by simp) hne.2.1 hne.2.2
    exact hne.1 (by simpa using this)

/-- The entries of the list of a vector. -/
theorem discEntry_ofFn {n : ℕ} (x : Fin n × Fin 7 → ℕ) (t : Fin n) (k : Fin 7) :
    discEntry ((List.finRange n).flatMap fun t => List.ofFn fun k => x (t, k)) t k = x (t, k) := by
  rw [discEntry, getD_flatMap_block _ 7 (fun a => by simp) _ t (by simp) k k.isLt,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp

/-- **The official condition as a check.** A vector of coordinates for the tetrahedra of a list
`ts` has at most one nonzero square type in each tetrahedron exactly when the list of its entries,
written as in the official input code `NormalSurfaces.inputCode`, passes the check. -/
theorem hasOneSquareType_iff_isQuadList (ts : List (List ℕ)) (x : Fin ts.length × Fin 7 → ℕ) :
    HasOneSquareType x ↔ isQuadList ts
      ((List.finRange ts.length).flatMap fun t => List.ofFn fun k => x (t, k)) = true := by
  rw [isQuadList_iff_hasOneSquareType]
  exact iff_of_eq (congrArg _ (funext fun p => (discEntry_ofFn x p.1 p.2).symm))

end Published2.Links.NormalSurface
