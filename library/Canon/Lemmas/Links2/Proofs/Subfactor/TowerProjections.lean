import Canon.Lemmas.Links2.Proofs.Subfactor.TowerShift

/-!
# The Jones projections in later algebras of a tower

The algebras of a Jones tower of the proofs are not contained in each other, so each Jones
projection occurs in every later algebra. In the union of the algebras, which is an official Jones
tower, all these elements are the official Jones projection.

## Main statement

* `Published2.Links.Subfactor.toUnion_projIn`
-/

universe u

namespace Published2.Links.Subfactor

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  {N : Canon.Subfactor M} (T : N.JonesTower)

/-- **A Jones projection in a later algebra** of the tower `T` is the projection of the official
Jones tower `isJonesTower_levels`. -/
theorem toUnion_projIn {i n : ℕ} (h : i + 2 ≤ n) :
    T.toUnion n (T.projIn h) = jonesProjections T (i + 1) :=
  T.toUnion_inclLE h (T.proj i)

end Published2.Links.Subfactor
