import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Linking

/-!
# The crossing of the moving end with its own string

When the moving end of a string runs along the chord number `k` of a curve it crosses the part of
the string that is already laid and the stretch on which it arrived. The sum of these crossings,
counted from the potentials at the two ends of the chord, is an integer.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.selfCrossing`: this integer.
-/

namespace LatticeConjectures.PlaquetteCurves

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (r : V → D)
  (dir : E → D)

/-- The crossing of the chord number `k` of the curve of `p` with the string of the curve laid
before it, less the loss at the cut of the hexagon, and one more at an entry along an edge. -/
def selfCrossing (p : P) (k : ℕ) : ℤ :=
  let x := fun i => L.next^[i] (L.start p)
  let y := fun i => L.chord (x i)
  let P' := passedKernel Γ r dir
  (∑ i ∈ Finset.range k, (P' (y i) (y k) - P' (x i) (y k) - P' (y i) (x k) + P' (x i) (x k))) -
    P' (x k) (y k) + 1 - before (hexagonKey Γ r (y k)) (hexagonKey Γ r (x k))

end LatticeConjectures.PlaquetteCurves
