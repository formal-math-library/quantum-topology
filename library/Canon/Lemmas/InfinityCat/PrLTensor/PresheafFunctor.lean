import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.CatInftyTimes.MemberMaps
import Canon.Lemmas.InfinityCat.CatInftyTimes.Universe
import Canon.Lemmas.Supplements.PresentableMorita.FreeCocompletion

/-!
# Presheaves as a symmetric monoidal functor

The infinity-category of presheaves on a small infinity-category is its free cocompletion, and
presheaves on a product are the tensor product of the presentable infinity-categories of
presheaves.  So presheaves are a symmetric monoidal functor from small infinity-categories, with
their products, to presentable infinity-categories, and each small infinity-category has a natural
map to its presheaves.

See more: Lurie, *Higher algebra*, Section 4.8.1.

## Main definition

* `InfinityCat.PresheafFunctor q φ`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Presheaves as a symmetric monoidal functor: a functor to a model `V` of the presentable
infinity-categories, with a natural map from each small infinity-category to its value, its free
cocompletion. -/
structure PresheafFunctor {V : SSet.{w + 1}} (q : V ⟶ NFin.{w + 1})
    (φ : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}) where
  functor : CatInftyTimes.{w} ⟶ V
  functor_proj : functor ≫ q = CatInftyTimes.proj
  isCoCartesianEdge e : IsCoCartesianEdge CatInftyTimes.proj e →
    IsCoCartesianEdge q (functor.app _ e)
  yoneda : SSet.uliftFunctor.{w + 2}.obj CatInftyTimes.{w} ⊗ Δ[1] ⟶ CatInftyTimes.{w + 1}
  ι₀_yoneda : ι₀ ≫ yoneda = CatInftyTimes.raise
  ι₁_yoneda : ι₁ ≫ yoneda = SSet.uliftFunctor.{w + 2}.map functor ≫ φ ≫ PrLTensor.inclusion
  yoneda_proj : yoneda ≫ CatInftyTimes.proj =
    fst _ _ ≫ SSet.uliftFunctor.{w + 2}.map CatInftyTimes.proj ≫ NFin.ofULift
  isFreeCocompletion (X : CatFamily.{w}) : ∃ (Y : Fin X.card → CatObj.{w + 1})
    (j : ∀ i, SSet.uliftFunctor.{w + 1}.obj (X.member i) ⟶ (Y i).carrier),
      SSet.yonedaEquiv (lift (SSet.const (ULift.up (CoherentNerve.vertexOf X))) (𝟙 Δ[1]) ≫
          yoneda) =
        (CoherentNerve.nerveEdge
          (CatFamily.homOfMembers (X := (CatFamily.uliftObj.{w + 1} X).2) j)).edge ∧
      ∀ i, Supplements.IsFreeCocompletion.{w} (j i)

end InfinityCat

end
