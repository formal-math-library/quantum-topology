/-
Over vector spaces a bimodule functor is determined by its underlying functor.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence
import Canon.Lemmas.TensorCat.LineatorExt

/-!
# Bimodule functors over vector spaces are determined by their functors

Every natural transformation between bimodule functors over the finite-dimensional vector spaces
is a bimodule transformation. For the identity transformation this says that two bimodule functors
with one underlying functor have the same structure isomorphisms.

## Main result

* `Published2.VectBimodule.ext_toFunctor`: equality of bimodule functors.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FiniteModules

universe w

namespace Published2.VectBimodule

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) N]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N]

/-- Two bimodule functors over the finite-dimensional vector spaces with the same underlying
functor are equal, when the actions on the source are right exact and linear in each variable. -/
theorem ext_toFunctor
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    {F G : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) M N}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F with | @mk T l r e mid =>
  cases G with | @mk T' l' r' e' mid' =>
  dsimp only at h
  subst h
  have key := @isBimoduleTransformation_of_natTrans k _ M _ _ _ _ _ N _ _ _ _ _ hMl hMr T T l r
    l' r' e (𝟙 T)
  refine BimoduleFunctor.ext_of_δ _ _ rfl (fun V m => heq_of_eq ?_) fun m V => heq_of_eq ?_
  · have h1 := key.1 V m
    rw [NatTrans.id_app, NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Category.comp_id] at h1
    exact h1
  · have h1 := key.2 m V
    rw [NatTrans.id_app, NatTrans.id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      Category.comp_id] at h1
    exact h1

end Published2.VectBimodule
