import Canon.Lemmas.Grid.SignedCountOp
import Canon.Lemmas.Links3.Grid.RectangleCount

/-!
# Signed counts of empty rectangles

`Grid.Diagram.signedCountOp` counts with signs, on the generators `U^m x`, the empty rectangles
whose multiplicities at the `X`s are prescribed and that avoid the `O`s of some columns.  The
identification `Grid.monomialEquiv` of the free modules carries it to
`Published3.Grid.rectangleCount`.
-/

namespace Published.Links.SignedRectangleCount

open Grid

variable {n : ℕ} (G : Diagram n) {k : Type*} [CommRing k]

/-- **`Grid.Diagram.signedCountOp` agrees with `Published3.Grid.rectangleCount`**, for the same
signs and for the rectangles with the prescribed multiplicities. -/
theorem monomialEquiv_signedCountOp (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (v : Fin n → ℤ)
    (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (G.signedCountOp k S Z v c) = Published3.Grid.rectangleCount G k S
      (fun r => G.ChainCond Z v r.chain) (monomialEquiv n k c) :=
  Published3.Grid.monomialEquiv_eq_rectangleCount
    (fun x m => by simp [Diagram.signedCountOp_single]) c

end Published.Links.SignedRectangleCount
