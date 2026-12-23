import Canon.Lemmas.Grid.LegacyComplex
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.Torsion.DegreePart

/-!
# The multi-degree of a generator and the summands of minus grid homology

The proofs about grid homology use the Alexander multi-degree `Grid.Diagram.multiDegree` of a
generator `U^m x`, indexed by numbers of the components, and the summands
`Grid.Diagram.gradedHomologyPiece` of the homology of the signed count of rectangles.  The official
notions are the level `Grid.monomialLevel` of `U^m x` in the Alexander filtration, indexed by the
components, and the summands `Grid.Diagram.minusHomologyPiece` of minus grid homology.

## Main results

* `multiDegree_eq_monomialLevel`: the multi-degree is the official level.
* `minusHomology_eq`: for the signs of a sign assignment, and for all signs when `2 = 0`, minus grid
  homology with its summands is the homology of the signed count.
-/

namespace Published2.Links.GridHomology

variable {n : ℕ}

/-- The multi-degree of the generator `U^m x`, whose coordinates are numbered by `e`, is the
official level of `U^m x` in the Alexander filtration: the coordinate of number `i` is the
coordinate at the component of number `i`, for every grid diagram, numbering and generator. -/
theorem multiDegree_eq_monomialLevel {l : ℕ} (G : GridDiagram n)
    (e : (Grid.Legacy.toDiagram G).Component ≃ Fin l) (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ)
    (i : Fin l) :
    (Grid.Legacy.toDiagram G).multiDegree e (x, m) i =
      Grid.monomialLevel G m x ((Grid.Legacy.componentEquiv G).symm (e.symm i)) := by
  rw [Grid.Legacy.monomialLevel_apply, Equiv.apply_symm_apply]
  rfl

/-- **The minus version of grid homology.** If `2 = 0` in `k` or `S` is the sign function of a sign
assignment, then the official minus homology of `G`, with its gradings, is the homology of the
signed count of rectangles, with the classes of the cycles of each bidegree. -/
theorem minusHomology_eq (G : Grid.Diagram n) (k : Type*) [CommRing k] {S : Grid.EmptyRectB n → ℤˣ}
    (hS : Grid.IsSignFunction k S) :
    G.minusHomology k S = ⟨G.gradedHomology k S, G.gradedHomologyPiece k S⟩ := by
  unfold Grid.Diagram.minusHomology Grid.Diagram.gradedHomology Grid.Diagram.gradedHomologyPiece
  rw [G.minusDifferential_eq k S hS]

end Published2.Links.GridHomology
