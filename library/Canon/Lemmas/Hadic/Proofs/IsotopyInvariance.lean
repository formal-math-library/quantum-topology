/-
The universal invariant of bottom tangles is an isotopy invariant of framed tangles.
-/
import Canon.Lemmas.Hadic.Proofs.FramedInvariance
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Framed

/-!
# The universal invariant as an isotopy invariant

The universal invariant of a bottom tangle is computed from a diagram.  Diagrams of one framed
tangle in a box, up to isotopy, differ by framed Turaev moves, so they have the same universal
invariant: for a ribbon Hopf algebra over a commutative ring, in the algebraic tensor powers, and
for a topological ribbon Hopf algebra over `k⟦X⟧`, in the completed ones.  The directions of the
components of a bottom tangle are those from the right to the left end point, so framed tangles
without directions are enough.

## Main results

* `Hopf.universalInvariant_eq_of_ofRows_eq`, `Hadic.bottomTangleInvariant_eq_of_ofRows_eq`:
  diagrams of isotopic framed tangles have the same universal invariant.
-/

open PowerSeries TensorProduct Diagram Diagram.Sliced
open FurtherNotions.UndirectedTangle (ofRows sameFramed_of_ofRows_eq)

/-- **The universal invariant is an isotopy invariant**: diagrams of one framed tangle in a box, up
to isotopy, have the same universal invariant for a ribbon Hopf algebra. -/
theorem Hopf.universalInvariant_eq_of_ofRows_eq {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) {n : ℕ}
    {w w' : List (List Elementary)} {h : IsSliced w (2 * n) 0} {h' : IsSliced w' (2 * n) 0}
    (e : ofRows w h = ofRows w' h') :
    universalInvariant k R v w n = universalInvariant k R v w' n :=
  Supplements.FramedMoves.universalInvariant_eq_of_framedSetoid hv
    (sameFramed_of_ofRows_eq e).2.2

/-- **The universal invariant is an isotopy invariant**: diagrams of one framed tangle in a box, up
to isotopy, have the same universal invariant for a topological ribbon Hopf algebra `A` over `k⟦X⟧`
with universal R-matrix `R`, ribbon element `v` and balancing element `u v⁻¹`. -/
theorem Hadic.bottomTangleInvariant_eq_of_ofRows_eq {k A : Type*} [CommRing k] [Ring A]
    [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
    {R : completedTensor k A A} {v : A} (h : IsAntipode k Δ ε S)
    (hv : IsRibbonElement k Δ ε S R v) {n : ℕ} {w w' : List (List Elementary)}
    {hw : IsSliced w (2 * n) 0} {hw' : IsSliced w' (2 * n) 0} (e : ofRows w hw = ofRows w' hw') :
    bottomTangleInvariant k S R (drinfeldElement k S R * Ring.inverse v) w n =
      bottomTangleInvariant k S R (drinfeldElement k S R * Ring.inverse v) w' n :=
  bottomTangleInvariant_eq_of_framedSetoid k h hv (sameFramed_of_ofRows_eq e).2.2
