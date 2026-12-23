import Canon.KnotFloer.Tau.Proofs.TorusGridPresents
import Canon.Published3.Grid.TorusGrid

/-!
# The grid diagrams of torus knots agree

The reflected diagram of the computation of `τ` is the standard grid diagram of the torus link
`T(p, q)`, and it presents the torus knot when `p` and `q` are coprime.

## Main results

* `Published3.Links.TorusGridMirror.shiftGridMirror_eq`: the diagrams are equal.
* `Published3.Links.TorusGridMirror.presents_torusGrid`: the standard diagram presents the knot.
-/

namespace Published3.Links.TorusGridMirror

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- **The diagrams agree.** -/
theorem shiftGridMirror_eq :
    Grid.Diagram.shiftGridMirror p q (NeZero.pos p) (NeZero.pos q) = Grid.torusGrid p q :=
  rfl

/-- The standard grid diagram of `T(p, q)` presents the torus knot. -/
theorem presents_torusGrid (hp : 2 ≤ p) (h : Int.gcd (p : ℤ) q = 1) :
    (Grid.torusGrid p q).Presents (Knot.torusKnot p q h) :=
  Grid.Diagram.presents_shiftGridMirror (hp := NeZero.pos p) (hq := NeZero.pos q) hp h

end Published3.Links.TorusGridMirror
