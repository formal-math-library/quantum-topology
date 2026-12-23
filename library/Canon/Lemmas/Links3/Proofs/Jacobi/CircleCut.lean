/-
The two maps that cut the circle of a Jacobi diagram.
-/
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Published2.JacobiDiagram.OpenCircle

/-!
# Cutting the circle of a Jacobi diagram

The map `Jacobi.lineCut` of the proofs takes the class of a diagram on the circle to the class of
the same diagram on the line. It is the official isomorphism `Published2.JacobiDiagram.openCircle`
for a skeleton of one circle.
-/

open Jacobi

namespace Published3.Links

/-- **The two maps that cut the circle are equal.** -/
theorem openCircle_eq_lineCut (k : Type*) [CommRing k] [Invertible (2 : k)] (x : ClosedSpace k) :
    Published2.JacobiDiagram.openCircle k (fun _ : Unit => SiteKind.circle) () rfl
      (fun _ h => absurd rfl h) x = lineCut k x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]; rfl
  | hof D =>
    rw [lineCut_of]
    exact Published2.JacobiDiagram.cutCircle_of (κ := fun _ : Unit =>
      SiteKind.circle) rfl (Function.update_self ..) (fun _ h => absurd rfl h)
      (fun _ h => absurd rfl h) D
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]; rfl
  | hsmul r a ha => rw [map_smul, map_smul, ha]; rfl

end Published3.Links
