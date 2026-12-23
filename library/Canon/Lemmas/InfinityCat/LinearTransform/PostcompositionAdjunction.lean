import Canon.Lemmas.InfinityCat.LinearTransform.Postcomposition
import Canon.Lemmas.InfinityCat.SectionPostcomposition

/-!
# Composition with an adjunction of linear functors

An adjunction of linear functors between two tensored infinity-categories gives an adjunction
between the infinity-categories of linear functors into them, by composition.

## Main definitions and results

* `InfinityCat.IsLinearAdjunction.postcomposition`: the adjunction of compositions.
* `InfinityCat.IsLinearAdjunction.cocontinuousPostcomposition`: its cocontinuous case.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {E₀ E₁ : SSet.QCat.{u}}
  {s₀ : E₀.obj ⟶ A} {s₁ : E₁.obj ⟶ A} {F : E₀ ⟶ E₁} {G : E₁ ⟶ E₀} {adj : Adjunction F G}
  [InnerFibration s₀] [InnerFibration s₁] {P : (M ⟶ E₀.obj) → Prop} {Q : (M ⟶ E₁.obj) → Prop}

/-- An adjunction of linear functors gives an adjunction of infinity-categories of linear functors
by composition. -/
noncomputable def IsLinearAdjunction.postcomposition (hadj : IsLinearAdjunction p s₀ s₁ adj)
    (hF : ∀ H, IsLinearFunctor p r s₀ H → P H → Q (H ≫ F.hom))
    (hG : ∀ H, IsLinearFunctor p r s₁ H → Q H → P (H ≫ G.hom)) :
    Adjunction (C := linearFunctorsOnQCat p r s₀ P) (D := linearFunctorsOnQCat p r s₁ Q)
      (ObjectProperty.homMk (linearPostcomposition hadj.1 hF))
      (ObjectProperty.homMk (linearPostcomposition hadj.2.1 hG)) :=
  hadj.isOver.postcompositionOfEq (fun H _ hH => ⟨hH.1.comp hadj.1, hF H hH.1 hH.2⟩)
    (fun H _ hH => ⟨hH.1.comp hadj.2.1, hG H hH.1 hH.2⟩) (linearFunctorsOn_eq P)
    (linearFunctorsOn_eq Q) _ _

/-- An adjunction of linear functors with colimit-preserving underlying functors gives an
adjunction of the infinity-categories of colimit-preserving linear functors by composition. -/
noncomputable def IsLinearAdjunction.cocontinuousPostcomposition
    (hadj : IsLinearAdjunction p s₀ s₁ adj)
    (hF : SSet.PreservesSmallColimits.{w} hadj.1.underlying)
    (hG : SSet.PreservesSmallColimits.{w} hadj.2.1.underlying) :
    Adjunction
      (C := linearFunctorsOnQCat p r s₀ fun H =>
        ∃ h : IsLinearFunctor p r s₀ H, SSet.PreservesSmallColimits.{w} h.underlying)
      (D := linearFunctorsOnQCat p r s₁ fun H =>
        ∃ h : IsLinearFunctor p r s₁ H, SSet.PreservesSmallColimits.{w} h.underlying)
      (ObjectProperty.homMk (InfinityCat.cocontinuousPostcomposition (r := r) hadj.1 hF))
      (ObjectProperty.homMk (InfinityCat.cocontinuousPostcomposition (r := r) hadj.2.1 hG)) :=
  hadj.postcomposition _ _

/-- The counit of the adjunction of compositions is composition with the counit. -/
theorem IsLinearAdjunction.cocontinuousPostcomposition_counit_ι
    (hadj : IsLinearAdjunction p s₀ s₁ adj)
    (hF : SSet.PreservesSmallColimits.{w} hadj.1.underlying)
    (hG : SSet.PreservesSmallColimits.{w} hadj.2.1.underlying) :
    (hadj.cocontinuousPostcomposition (r := r) hF hG).counit ≫
        (cocontinuousLinearFunctors.{w} p r s₁).ι =
      ((cocontinuousLinearFunctors.{w} p r s₁).ι ▷ Δ[1]) ≫ postcompTransformation M adj.counit :=
  hadj.isOver.postcompositionOfEq_counit_ι _ _ (linearFunctorsOn_eq _) (linearFunctorsOn_eq _) _ _

end InfinityCat
