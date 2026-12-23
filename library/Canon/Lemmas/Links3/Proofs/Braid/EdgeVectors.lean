import Canon.Published3.Braid.EdgeVectors

/-!
# Cells of pairs of points on edges

The proofs lift the triangle of the pairs of points on an edge, and the rectangle of the pairs of
points on two edges, to the sheet of the Lawrence–Krammer cover that comes from logarithms in the
lower half plane.  The official lifts start at the base point.  They differ by the covering
transformation `q ^ ⌈n / 2⌉`, and so do their classes.

## Main results

* `Published3.Links.EdgeVectors.triangleVector_eq`, `rectangleVector_eq`: the vectors in the
  homology of the cover over a field of fractions.
-/

open Braid Braid.LKCover TensorProduct

namespace Published3.Links.EdgeVectors

variable {n : ℕ} (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]

/-- **The vector of an edge** is that of the proofs, moved to the sheet of the base point. -/
theorem triangleVector_eq (a : Fin (n - 1)) :
    LawrenceKrammer.triangleVector F a = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
      (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0)) • triVec F n a :=
  (LawrenceKrammer.baseChange_edgeTriangle_iff F a _).1
    (LawrenceKrammer.existsUnique_triangleVector F a).choose_spec.1

/-- **The vector of two edges** is that of the proofs, moved to the sheet of the base point. -/
theorem rectangleVector_eq {a b : Fin (n - 1)} (hab : a < b) :
    LawrenceKrammer.rectangleVector F hab = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
      (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0)) • sqVec F n hab :=
  (LawrenceKrammer.baseChange_edgeRectangle_iff F hab _).1
    (LawrenceKrammer.existsUnique_rectangleVector F hab).choose_spec.1

end Published3.Links.EdgeVectors
