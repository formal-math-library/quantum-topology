import Canon.HigherCat.Duals.Witnesses.PicardSpace
import Canon.Lemmas.Links2.Proofs.GammaMonoid.Discrete

/-!
# The Γ-space of a simplicial commutative monoid

The proofs form the Γ-space of a simplicial commutative monoid as a Γ-object in 0-uple simplicial
spaces, that is, in diagrams of spaces on a point.  It is the official Γ-space, with each of its
values as such a diagram.
-/

open CategoryTheory

namespace Published2.Links.GammaMonoid

universe u

/-- The Γ-space of a simplicial commutative monoid `N` in the proofs is the official one, followed
by the functor that takes a space to the constant diagram, for all `N`. -/
theorem gammaSpace_eq (N : SimplicialObject AddCommMonCat.{u}) :
    HigherCat.gammaSpace N =
      Published2.GammaMonoid.gammaSpace.obj N ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ := by
  unfold Published2.GammaMonoid.gammaSpace
  rw [gammaSet_eq]
  rfl

end Published2.Links.GammaMonoid
