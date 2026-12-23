import Canon.Lemmas.Grid.RectThroughHomotopy
import Canon.Lemmas.Links3.Grid.RectangleCount

/-!
# Counts of rectangles on the generators `U^m x`

The operators `Grid.Diagram.rectOp` and `Grid.Diagram.rectOpThrough` count with signs, on the
generators `U^m x`, the empty rectangles that avoid the `X`s of some columns, and those that contain
a given `X`.  The identification `Grid.monomialEquiv` of the free modules carries them to
`Published3.Grid.rectangleCount`.

## Main results

* `Published3.Links.RectangleCount.monomialEquiv_rectOp`: the rectangles that avoid the `X`s of some
  columns.
* `Published3.Links.RectangleCount.monomialEquiv_rectOpThrough`: the rectangles that contain one
  `X`.
-/

open Grid Grid.Diagram

namespace Published3.Links.RectangleCount

variable {n : ℕ} (G : Grid.Diagram n) {k : Type*} [CommRing k]

/-- **The rectangles that avoid the `X`s of some columns.** The identification of the free module on
the generators `U^m x` with the grid complex carries the count `Grid.Diagram.rectOp` to the official
count. -/
theorem monomialEquiv_rectOp (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n))
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (G.rectOp k S B v) = Published3.Grid.rectangleCount G k S
      (fun r => ∀ i ∈ B, r.chain (i, G.X i) = 0) (monomialEquiv n k v) :=
  Published3.Grid.monomialEquiv_eq_rectangleCount (fun x m => by
    simp [rectOp, weightedChainOp, chainTermOn]) v

/-- **The rectangles that contain one `X`.** The identification of the free module on the generators
`U^m x` with the grid complex carries the count `Grid.Diagram.rectOpThrough` to the official
count. -/
theorem monomialEquiv_rectOpThrough (S : EmptyRectB n → ℤˣ) (j : Fin n)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (G.rectOpThrough k S j v) = Published3.Grid.rectangleCount G k S
      (fun r => r.chain (j, G.X j) = 1) (monomialEquiv n k v) :=
  Published3.Grid.monomialEquiv_eq_rectangleCount (fun x m => by
    simp [rectOpThrough, weightedChainOp, chainTermOn]) v

end Published3.Links.RectangleCount
