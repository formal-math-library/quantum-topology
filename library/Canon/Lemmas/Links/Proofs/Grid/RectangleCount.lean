import Canon.Lemmas.Links3.Grid.RectangleCount

/-!
# Counts of empty rectangles without signs

`Grid.Diagram.countOp` counts without signs, on the generators `U^m x`, the empty rectangles whose
multiplicities at the `X`s are prescribed and that avoid the `O`s of some columns.  The
identification `Grid.monomialEquiv` of the free modules carries it to
`Published3.Grid.rectangleCount` with all signs equal to `1`.
-/

namespace Published.Links.Grid

open _root_.Grid

variable {n : ℕ} (G : Diagram n) {k : Type*} [CommRing k]

/-- **`Grid.Diagram.countOp` agrees with `Published3.Grid.rectangleCount`**, with all signs equal to
`1`, for the rectangles with the prescribed multiplicities. -/
theorem monomialEquiv_countOp (Z : Finset (Fin n)) (v : Fin n → ℤ)
    (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (G.countOp k Z v c) = Published3.Grid.rectangleCount G k (fun _ => 1)
      (fun r => G.ChainCond Z v r.chain) (monomialEquiv n k c) :=
  Published3.Grid.monomialEquiv_eq_rectangleCount (fun x m => by simp [Diagram.countOp_single]) c

end Published.Links.Grid
