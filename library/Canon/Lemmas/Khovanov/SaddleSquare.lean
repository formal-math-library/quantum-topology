/-
The sides of the square of saddle maps between the four smoothings of two crossings.
-/
import Canon.Khovanov.Saddle

/-!
# The sides of the square of two crossings

Let `a`, `b` be two different crossings of a diagram `D₁`.  The four diagrams `D₁(∗uv)` in which
`a` is smoothed by `u` and `b` by `v` are the corners of a square.  This file defines the four
diagrams and the linear maps between their chains along the sides of the square: each is the map
of a saddle.

## Main definitions

* `Diagram.PD.resolveTwo D a b hab u v`: the diagram `D(∗uv)`.
* `KhovanovB.saddleSquareFst R D₁ a b hab v`: the side from `D₁(∗0v)` to `D₁(∗1v)`.
* `KhovanovB.saddleSquareSnd R D₁ a b hab u`: the side from `D₁(∗u0)` to `D₁(∗u1)`.
-/

namespace Diagram

namespace PD

/-- The diagram `D(∗uv)`: the crossing `a` of `D` is replaced by its `0`-smoothing (`u = false`)
or its `1`-smoothing (`u = true`), and the crossing `b`, a different one, by its `0`-smoothing
(`v = false`) or its `1`-smoothing (`v = true`).  The crossing `a` is smoothed first; in the
diagram that is left, `b` is the crossing `unskip a b`.  The crossings of `D(∗uv)` are the
crossings of `D` other than `a` and `b`, in their order. -/
def resolveTwo (D : PD) (a b : D.Crossing) (hab : a ≠ b) (u v : Bool) : PD :=
  (D.resolve a u).resolve (unskip a b hab.symm) v

end PD

end Diagram

namespace KhovanovB

open Diagram

variable (R : Type*) [CommRing R] (D₁ : PD) (a b : D₁.Crossing) (hab : a ≠ b)

/-- The side of the square from the chains of `D₁(∗0v)` to the chains of `D₁(∗1v)`, which changes
the smoothing of `a`: a chain of `D₁(∗0v)` is taken as a chain of the `0`-smoothing of `a` in
`D₁`, over the enhanced states with the smoothing `v` at `b`; the saddle map at the crossing `a`
of `D₁` is applied; and the part of the result over the enhanced states with the smoothing `v`
at `b` is read as a chain of `D₁(∗1v)`. -/
def saddleSquareFst (v : Bool) :
    (EnhancedState (D₁.resolveTwo a b hab false v) → R) →ₗ[R]
      (EnhancedState (D₁.resolveTwo a b hab true v) → R) :=
  resolvePart R (D₁.resolve a true) (PD.unskip a b hab.symm) v ∘ₗ saddleMap R D₁ a ∘ₗ
    resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v

/-- The side of the square from the chains of `D₁(∗u0)` to the chains of `D₁(∗u1)`, which changes
the smoothing of `b`: the saddle map at the crossing `b` of the diagram `D₁` smoothed by `u` at
`a`. -/
def saddleSquareSnd (u : Bool) :
    (EnhancedState (D₁.resolveTwo a b hab u false) → R) →ₗ[R]
      (EnhancedState (D₁.resolveTwo a b hab u true) → R) :=
  saddleMap R (D₁.resolve a u) (PD.unskip a b hab.symm)

end KhovanovB
