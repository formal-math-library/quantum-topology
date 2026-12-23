/-
Functions on closed 3-manifolds with the rules of the Euler characteristic of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Skein functions

The Euler characteristic of the top summand of instanton homology, as a polynomial in the
eigenvalues of the grading surface, is an invariant of the marked manifold, adds up in surgery
triangles, and is known for products of a surface and the circle.  These rules determine it on the
circle closures of links.

## Main definitions

* `InstantonKnot.Marked.IsSkeinFunction χ`: the rules.
-/

open LaurentPolynomial

namespace FurtherProofs.InstantonKnot

/-- The function `χ` is an invariant, adds up in surgery triangles, where the manifold with the
larger first Betti number has the value of the next one less that of the one before, and has the
values of the surface of genus `g` on its product with the circle. -/
structure Marked.IsSkeinFunction (χ : Marked → ℤ[T;T⁻¹]) : Prop where
  isDiffeo : ∀ {A B : Marked}, A.IsDiffeo B → χ A = χ B
  triangle_fst : ∀ {A B C : Marked}, A.IsTriangle B C → A.betti = B.betti + 1 → χ B - χ C = χ A
  triangle_snd : ∀ {A B C : Marked}, A.IsTriangle B C → B.betti = A.betti + 1 → χ C - χ A = χ B
  triangle_thd : ∀ {A B C : Marked}, A.IsTriangle B C → C.betti = A.betti + 1 → χ A - χ B = χ C
  isProduct : ∀ {A : Marked}, A.IsProduct → χ A = -(T 1 - 2 + T (-1)) ^ ((A.betti - 3) / 2)

end FurtherProofs.InstantonKnot
