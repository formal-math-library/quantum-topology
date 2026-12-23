/-
What the theorems on links in balls need of the maps of movies.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.FoamCategories.Lasagna.LinkKhR

/-!
# The core facts about maps of movies

The functor on linked balls, the sweep-around property and the lasagna algebra of Khovanov–Rozansky
homology use of movies only that links have pictures, that every cobordism between drawn links has
exactly one map, and the degree of that map.

## Main definitions

* `FloerLinks.Ball.HasOneMovieMap N k`: every cobordism between drawn links has one map.
* `FloerLinks.Ball.HasMovieDegree N k`: that map has bidegree `(0, (1 - N) χ)`.
-/

open FoamCat Knot
open scoped Manifold ContDiff

namespace FloerLinks.Ball

variable (N : ℕ) (k : Type) [CommRing k]

/-- Every link cobordism between drawn links is presented by a movie, and all the movies
presenting it have one map. -/
def HasOneMovieMap : Prop :=
  ∀ (X Y : DrawnLink) (S : LinkCobordism X.link Y.link), ∃! f, IsMovieMap N k X Y S f

/-- The map of a movie keeps the homological degree and moves the quantum degree by `(1 - N) χ`. -/
def HasMovieDegree : Prop :=
  ∀ (X Y : DrawnLink) (S : LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram), IsMovieMap N k X Y S f →
    ∀ p, ∀ x ∈ KhR.part N k X.diagram p, f x ∈ KhR.part N k Y.diagram
      (p + (0, (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface))

/-- Every link of space has a picture. -/
def HasPictures : Prop :=
  ∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), Nonempty (LinkPicture L)

end FloerLinks.Ball
