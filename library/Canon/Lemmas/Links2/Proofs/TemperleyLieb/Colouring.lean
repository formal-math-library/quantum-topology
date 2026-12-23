import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Published2.PartitionMap

/-!
# Colourings of planar matchings and maps of partitions

A colouring of the boundary points of a planar matching by two colours, constant on each arc, is a
labelling that fits the partition of the points into the ends of the arcs, and the matrix of these
colourings is the matrix of the official map between tensor powers attached to this partition. The
proofs use two colours only; the official notions allow any set of labels.

## Main results

* `isColouring_iff_fits`: two-colourings are the labellings by two labels that fit.
* `colourMatrix_eq_matrix`: the matrices agree, for two labels.
-/

namespace Published2.Links.TemperleyLieb

open Canon

variable {n m : ℕ}

/-- A two-colouring of the boundary points is constant on the arcs of a planar matching exactly if
it fits, as a labelling by two labels, the partition into the ends of the arcs. -/
theorem isColouring_iff_fits (D : PlanarMatching n m) (a : Fin n → Bool) (b : Fin m → Bool) :
    D.IsColouring a b ↔
      PartitionMap.Fits (PartitionMap.arcs (matchingEquiv n m D)) (Sum.elim a b) := by
  refine ⟨?_, fun h x => (h x _ (.inr rfl)).symm⟩
  rintro h x y (rfl | rfl)
  exacts [rfl, (h x).symm]

/-- The matrix of the two-colourings of a planar matching is the official matrix, for two labels, of
the map between tensor powers attached to the partition into the ends of the arcs. -/
theorem colourMatrix_eq_matrix (D : PlanarMatching n m) :
    D.colourMatrix = PartitionMap.matrix ℕ (PartitionMap.arcs (matchingEquiv n m D)) := by
  classical
  ext a b
  exact if_congr (isColouring_iff_fits D a b) rfl rfl

end Published2.Links.TemperleyLieb
