/-
Adjunctions induced on functor infinity-categories by composition on the inside.
-/
import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.FunctorTransformations

/-!
# Precomposition adjunctions

An adjunction `F ⊣ G` between `C` and `D` induces, for every quasicategory `Z`, an adjunction
between `Fun(C, Z)` and `Fun(D, Z)` in which composition with `G` is left adjoint to composition
with `F`: the unit and the counit are induced by those of `F ⊣ G`, and the two triangle prisms
are exchanged.

## Main definitions

* `InfinityCat.Adjunction.precomposition`: the adjunction.
* `InfinityCat.Adjunction.identity`: the identity is adjoint to itself.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.Adjunction

variable {C D : SSet.QCat.{u}}

/-- The identity of a quasicategory is adjoint to itself by constant transformations. -/
def identity (X : SSet.QCat.{u}) : InfinityCat.Adjunction (𝟙 X) (𝟙 X) where
  unit := fst _ _
  counit := fst _ _
  ι₀_unit := ι₀_fst _
  ι₁_unit := (ι₁_fst _).trans (Category.comp_id _).symm
  ι₀_counit := (ι₀_fst _).trans (Category.comp_id _).symm
  ι₁_counit := ι₁_fst _
  left_triangle := ⟨fst _ _, (whiskerLeft_fst _ _).trans (Category.comp_id _).symm,
    (whiskerLeft_fst _ _).trans (Category.comp_id _).symm,
    (whiskerLeft_fst _ _).trans (Category.comp_id _).symm⟩
  right_triangle := ⟨fst _ _, (whiskerLeft_fst _ _).trans (Category.comp_id _).symm,
    (whiskerLeft_fst _ _).trans (Category.comp_id _).symm,
    (whiskerLeft_fst _ _).trans (Category.comp_id _).symm⟩

/-- Composition with the right adjoint is left adjoint to composition with the left adjoint. -/
def precomposition (Z : SSet.QCat.{u}) {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) :
    InfinityCat.Adjunction (funQCatPre Z G) (funQCatPre Z F) where
  unit := precompTransformation Z.obj adj.unit
  counit := precompTransformation Z.obj adj.counit
  ι₀_unit := by
    refine (lift_const_precompTransformation _ _).trans ?_
    rw [show CartesianMonoidalCategory.lift (𝟙 C.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      adj.unit = 𝟙 _ from adj.ι₀_unit, MonoidalClosed.pre_id]
    rfl
  ι₁_unit := by
    refine (lift_const_precompTransformation _ _).trans ?_
    rw [show CartesianMonoidalCategory.lift (𝟙 C.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      adj.unit = F.hom ≫ G.hom from adj.ι₁_unit, MonoidalClosed.pre_map]
    rfl
  ι₀_counit := by
    refine (lift_const_precompTransformation _ _).trans ?_
    rw [show CartesianMonoidalCategory.lift (𝟙 D.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      adj.counit = G.hom ≫ F.hom from adj.ι₀_counit, MonoidalClosed.pre_map]
    rfl
  ι₁_counit := by
    refine (lift_const_precompTransformation _ _).trans ?_
    rw [show CartesianMonoidalCategory.lift (𝟙 D.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      adj.counit = 𝟙 _ from adj.ι₁_counit, MonoidalClosed.pre_id]
    rfl
  left_triangle := by
    obtain ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    refine ⟨precompTransformation Z.obj τ, ?_, ?_, ?_⟩
    · exact (whiskerLeft_precompTransformation _ τ).trans
        ((congrArg (precompTransformation Z.obj) h₂).trans
          (precompTransformation_comp _ _).symm)
    · exact (whiskerLeft_precompTransformation _ τ).trans
        ((congrArg (precompTransformation Z.obj) h₀).trans
          (whiskerRight_precompTransformation _ _).symm)
    · exact (whiskerLeft_precompTransformation _ τ).trans
        ((congrArg (precompTransformation Z.obj) h₁).trans (precompTransformation_fst_comp _))
  right_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    refine ⟨precompTransformation Z.obj σ, ?_, ?_, ?_⟩
    · exact (whiskerLeft_precompTransformation _ σ).trans
        ((congrArg (precompTransformation Z.obj) h₂).trans
          (whiskerRight_precompTransformation _ _).symm)
    · exact (whiskerLeft_precompTransformation _ σ).trans
        ((congrArg (precompTransformation Z.obj) h₀).trans
          (precompTransformation_comp _ _).symm)
    · exact (whiskerLeft_precompTransformation _ σ).trans
        ((congrArg (precompTransformation Z.obj) h₁).trans (precompTransformation_fst_comp _))

end InfinityCat.Adjunction
