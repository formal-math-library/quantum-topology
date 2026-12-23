/-
The two readings of a diagram of a bottom tangle in the completed tensor powers.
-/
import Canon.Hadic.BottomTangleInvariant
import Canon.Lemmas.Hopf.TangleBeads

/-!
# The universal invariant as a product of the beads of a diagram

`Hadic.bottomTangleInvariant` follows each component of a bottom tangle along its direction and
multiplies the labels backwards.  On a diagram of a bottom tangle this is the product of the
lists `Diagram.Sliced.bottomBeads`, which are read from the left end points:
`Hadic.bottomTangleInvariant_eq_beadProduct`.
-/

open PowerSeries Diagram.Sliced

namespace Hadic

/-- On a diagram of a bottom tangle the universal invariant is the product of the beads met when
each component is followed against its direction from its left end point. -/
theorem bottomTangleInvariant_eq_beadProduct (k : Type*) [CommRing k] {A : Type*} [Ring A]
    [Algebra k⟦X⟧ A] (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (κ : A)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : IsBottomTangle w n) :
    bottomTangleInvariant k S R κ w n = beadProduct k S R κ n (bottomBeads w n) :=
  (if_pos hw).trans (congrArg (beadProduct k S R κ n) (Hopf.tangleBeads_eq_bottomBeads hw))

end Hadic
