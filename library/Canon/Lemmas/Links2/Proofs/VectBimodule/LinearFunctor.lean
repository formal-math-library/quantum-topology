import Canon.Lemmas.Links2.VectBimodule.Unique
import Canon.Lemmas.TensorCat.FiniteModules.VectLinearFunctor
import Canon.Published2.VectBimodule

/-!
# Linear functors over vector spaces as bimodule functors

The proofs make a right exact linear functor between bimodule categories over the finite-dimensional
vector spaces into a bimodule functor by `TensorCat.FiniteModules.vectLinearBimoduleFunctor`. This
is the official bimodule functor, as there is only one with a given underlying functor.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FiniteModules

universe w

namespace Published2.Links.VectBimodule

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) N]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N]

/-- The bimodule functor that the proofs make from a right exact linear functor `F` is the official
one, for all bimodule categories over vector spaces whose actions are right exact and linear in each
variable. -/
theorem vectLinearBimoduleFunctor_eq
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hNl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))
    (F : M ⥤ N) (hF : IsRightExactLinear k F) :
    vectLinearBimoduleFunctor hMl hNl hMr hNr hF =
      Published2.VectBimodule.bimoduleFunctor hMl hMr hNl hNr F hF :=
  Published2.VectBimodule.ext_toFunctor hMl hMr rfl

end Published2.Links.VectBimodule
