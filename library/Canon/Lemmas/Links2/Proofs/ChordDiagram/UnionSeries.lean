import Canon.Bridge.Proofs.ChordDiagram.Series
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Union
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.UnionSeries
import Canon.Published2.ChordUnion.Series

/-!
# The union of series of chord diagrams

In the proofs on finite type invariants two series of chord diagrams, on `a` and on `b` circles, are
put together along a bijection `e` of the circles with `a + b` circles. This is the disjoint union
`Published2.ChordUnion.unionSeries` of the two series with its circles renumbered as `e` says.

## Main results

* `Published2.Links.ChordDiagram.ofFramed_unionSeries`: series of framed chord diagrams.
* `Published2.Links.ChordDiagram.ofUnframed_unionSeries`: series of unframed chord diagrams.
-/

noncomputable section

open Canon.FiniteType (Skeleton FramedChordSpace ChordSpace)

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

variable {a b : ℕ} {R : Type*} [CommRing R]

/-- **The union of series of framed chord diagrams** of the proofs, along a bijection `e` of the
circles, is in every degree the official disjoint union, with the circles renumbered as `e` says. -/
theorem ofFramed_unionSeries (e : Fin a ⊕ Fin b ≃ Fin (a + b))
    (X : ∀ m, FramedChordSpace R (Skeleton.circles a) m)
    (Y : ∀ m, FramedChordSpace R (Skeleton.circles b) m) (n : ℕ) :
    (Space.Completed.ofFramedTerms (FramedChordSpace.unionSeries e X Y)).term n =
      Space.reindex R (renumbering e) ((ChordUnion.unionSeries R a b
        (Space.Completed.ofFramedTerms X) (Space.Completed.ofFramedTerms Y)).term n) := by
  have h : (ChordUnion.unionSeries R a b (Space.Completed.ofFramedTerms X)
      (Space.Completed.ofFramedTerms Y)).term n = ∑ p ∈ Finset.antidiagonal n,
        ChordUnion.union R a b (Space.ofFramed a p.1 R (X p.1)) (Space.ofFramed b p.2 R (Y p.2)) :=
    rfl
  rw [h, map_sum, ← Finset.sum_attach]
  exact (map_sum (Space.ofFramed (a + b) n R) _ _).trans
    (Finset.sum_congr rfl fun p _ => ofFramed_union e _ _ _)

/-- **The union of series of unframed chord diagrams** of the proofs, along a bijection `e` of the
circles, is in every degree the official disjoint union, with the circles renumbered as `e` says. -/
theorem ofUnframed_unionSeries (e : Fin a ⊕ Fin b ≃ Fin (a + b))
    (X : ∀ m, ChordSpace R (Skeleton.circles a) m) (Y : ∀ m, ChordSpace R (Skeleton.circles b) m)
    (n : ℕ) :
    (Completed.ofUnframedTerms (ChordSpace.unionSeries e X Y)).term n =
      ReducedSpace.reindex R (renumbering e) ((ChordUnion.reducedUnionSeries R a b
        (Completed.ofUnframedTerms X) (Completed.ofUnframedTerms Y)).term n) := by
  have h : (ChordUnion.reducedUnionSeries R a b (Completed.ofUnframedTerms X)
      (Completed.ofUnframedTerms Y)).term n = ∑ p ∈ Finset.antidiagonal n,
        ChordUnion.reducedUnion R a b (Space.ofUnframed a p.1 R (X p.1))
          (Space.ofUnframed b p.2 R (Y p.2)) := rfl
  rw [h, map_sum, ← Finset.sum_attach]
  exact (map_sum (Space.ofUnframed (a + b) n R) _ _).trans
    (Finset.sum_congr rfl fun p _ => ofUnframed_union e _ _ _)

end Published2.Links.ChordDiagram
