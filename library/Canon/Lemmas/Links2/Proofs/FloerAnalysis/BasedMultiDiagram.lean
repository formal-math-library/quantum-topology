import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerApplications.Based.TRI.RestrictedPoints

/-!
# Multi-diagrams without a count of circles

The proofs about holomorphic triangles use multi-diagrams `FarFloer.Based.MultiDiagram` in which the
number `d` of circles of a family is free.  In the official ones, `FloerAnalysis.MultiDiagram`, the
number `d + 1` is the genus plus the number of basepoints.

## Main results

* `officialEquiv`: the multi-diagrams with that count are the official ones.
* `isMultiPeriodicDomain_iff`, `isAdmissible_iff`: they have the same multi-periodic domains, and
  the same of them are admissible.
* `discClass_eq`: the classes of discs between generators are the official classes of Whitney disks
  for the tori of the two families.
-/

open HeegaardFloer Set

namespace Published2.Links.BasedMultiDiagram

variable {n : ℕ}

/-- The multi-diagrams in which the number of circles of a family plus one is the genus plus the
number of basepoints are the official multi-diagrams: the surface, the circles and the basepoints
stay the same. -/
def officialEquiv :
    {D : FarFloer.Based.MultiDiagram n // D.d + 1 = D.genus + D.k} ≃ FloerAnalysis.MultiDiagram n where
  toFun D :=
    { two_le := D.1.two_le
      genus := D.1.genus
      k := D.1.k
      d := D.1.d
      d_add_one := D.2
      d_pos := D.1.d_pos
      Surface := D.1.Surface
      isOfType := D.1.isOfType
      curve := D.1.curve
      w := D.1.w
      curve_isSmoothEmbedding := D.1.curve_isSmoothEmbedding
      curve_disjoint := D.1.curve_disjoint
      transverse := D.1.transverse
      no_triple_point := D.1.no_triple_point
      w_injective := D.1.w_injective
      w_notMem := D.1.w_notMem
      component := D.1.component }
  invFun D :=
    ⟨{ two_le := D.two_le
       genus := D.genus
       k := D.k
       d := D.d
       d_pos := D.d_pos
       Surface := D.Surface
       isOfType := D.isOfType
       curve := D.curve
       w := D.w
       curve_isSmoothEmbedding := D.curve_isSmoothEmbedding
       curve_disjoint := D.curve_disjoint
       transverse := D.transverse
       no_triple_point := D.no_triple_point
       w_injective := D.w_injective
       w_notMem := D.w_notMem
       component := D.component }, D.d_add_one⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A function on the surface of a multi-diagram with the count of circles is a multi-periodic
domain exactly when it is one of the official multi-diagram. -/
theorem isMultiPeriodicDomain_iff
    (D : {D : FarFloer.Based.MultiDiagram n // D.d + 1 = D.genus + D.k}) (φ : D.1.Surface → ℤ) :
    D.1.IsMultiPeriodicDomain φ ↔ (officialEquiv D).IsMultiPeriodicDomain φ :=
  Iff.rfl

/-- A multi-diagram with the count of circles is admissible exactly when the official multi-diagram
is. -/
theorem isAdmissible_iff (D : {D : FarFloer.Based.MultiDiagram n // D.d + 1 = D.genus + D.k}) :
    D.1.IsAdmissible ↔ (officialEquiv D).IsAdmissible :=
  Iff.rfl

/-- The classes of discs between two generators of a pair of families are the official homotopy
classes of Whitney disks between these points of the symmetric product, for the tori of the two
families, for every multi-diagram, with or without the count of circles. -/
theorem discClass_eq (D : FarFloer.Based.MultiDiagram n) {i j : Fin n} (x y : D.Generator i j) :
    D.DiscClass x y =
      WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 :=
  rfl

end Published2.Links.BasedMultiDiagram
