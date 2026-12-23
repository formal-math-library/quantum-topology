import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.HigherFusion.GappedBoundary.AlgCatC.Cells

/-!
# Bimodule categories and bimodule transformations

`Canon.BimoduleCategory` asks of a bimodule category that both actions be right exact and linear
in each variable; `TensorCat.BimoduleCategory` has the middle associator and its laws alone.  The
first is the second together with the linearity of the actions.  Under this correspondence the
regular bimodule category of a monoidal category is the same on both sides, and the bimodule
transformations between two bimodule functors are the natural transformations that commute with
the lineators, whichever direction of the lineators is used.

## Main results

* `Published2.Links.TensorCat.bimoduleCategoryEquiv`: the bimodule category structures.
* `Published2.Links.TensorCat.bimodCatC_regular`: the regular bimodule category
  `Canon.BimoduleCategory.regular` is `HigherFusion.BimodCatC.regular`.
* `Published2.Links.TensorCat.bimoduleTransformationEquiv`: bimodule transformations
  `Canon.BimoduleTransformation` are those of `TensorCat.IsBimoduleTransformation`.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace Published2.Links.TensorCat

section Category

variable (k : Type w) [Field k] (C D M : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- A bimodule category in the sense of `Canon.BimoduleCategory` is a bimodule category in the
sense of `TensorCat.BimoduleCategory` whose two actions are right exact and linear in each
variable. -/
def bimoduleCategoryEquiv : Canon.BimoduleCategory k C D M ≃
    {_B : BimoduleCategory C D M //
      IsRightExactBilinear k (MonoidalLeftAction.curriedAction C M) ∧
        IsRightExactBilinear k (MonoidalRightAction.curriedAction D M)} where
  toFun B :=
    ⟨{ middleAssocIso := B.middle
       middleAssocIso_hom_naturality := fun {c c' m m' d d'} f g h => by
        simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
          MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
          Category.assoc]
        rw [B.middle_naturality_right, reassoc_of% (B.middle_naturality c' g d),
          reassoc_of% (B.middle_naturality_left f m d)]
       pentagon_left := fun c c' m d => (B.pentagon_left c c' m d).symm
       pentagon_right := B.pentagon_right
       triangle_left := B.triangle_left
       triangle_right := B.triangle_right },
      ⟨fun c => isRightExactLinear_iff_other.2 (B.left_actionLeft c),
        fun m => isRightExactLinear_iff_other.2 (B.left_actionRight m)⟩,
      ⟨fun d => isRightExactLinear_iff_other.2 (B.right_actionRight d),
        fun m => isRightExactLinear_iff_other.2 (B.right_actionLeft m)⟩⟩
  invFun B :=
    { left_actionLeft := fun c => isRightExactLinear_iff_other.1 (B.2.1.1 c)
      left_actionRight := fun m => isRightExactLinear_iff_other.1 (B.2.1.2 m)
      right_actionRight := fun d => isRightExactLinear_iff_other.1 (B.2.2.1 d)
      right_actionLeft := fun m => isRightExactLinear_iff_other.1 (B.2.2.2 m)
      middle := B.1.middleAssocIso
      middle_naturality_left := fun f m d => by
        simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
          B.1.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
      middle_naturality := fun c _ _ g d => by
        simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
          B.1.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)
      middle_naturality_right := fun c m _ _ h => by
        simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
          B.1.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h
      pentagon_left := fun c c' m d => (B.1.pentagon_left c c' m d).symm
      pentagon_right := B.1.pentagon_right
      triangle_left := B.1.triangle_left
      triangle_right := B.1.triangle_right }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The regular bimodule categories of a linear monoidal category with right exact tensor product
correspond: in both senses the associator is the middle associator. -/
theorem bimoduleCategoryEquiv_regular [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteColimits (tensorRight X)] :
    (bimoduleCategoryEquiv k C C C (Canon.BimoduleCategory.regular k C)).1 =
      regularBimoduleCategory C :=
  rfl

end Category

section Regular

variable {k : Type w} [Field k]

/-- A bimodule category in the sense of `Canon.BimoduleCategory` between two tensor categories, on
an essentially small category with finite colimits, as a 1-morphism of tensor categories. -/
abbrev bimodCatC (A B : HigherFusion.TensorCatC k) (M : Type (w + 1)) [Category.{w} M]
    [Preadditive M] [Linear k M] [HasFiniteColimits M] [EssentiallySmall.{w} M]
    [MonoidalLeftAction B.carrier M] [MonoidalRightAction A.carrier M]
    (S : Canon.BimoduleCategory k B.carrier A.carrier M) : HigherFusion.BimodCatC k A B :=
  letI := (bimoduleCategoryEquiv k B.carrier A.carrier M S).1
  { carrier := M
    leftAction_bilinear := (bimoduleCategoryEquiv k B.carrier A.carrier M S).2.1
    rightAction_bilinear := (bimoduleCategoryEquiv k B.carrier A.carrier M S).2.2 }

/-- The regular bimodule category of a tensor category is the same in both senses. -/
theorem bimodCatC_regular (A : HigherFusion.TensorCatC k) :
    haveI (X : A.carrier) : PreservesFiniteColimits (tensorLeft X) := (A.tensor_bilinear.1 X).2.2
    haveI (X : A.carrier) : PreservesFiniteColimits (tensorRight X) := (A.tensor_bilinear.2 X).2.2
    bimodCatC A A A.carrier (Canon.BimoduleCategory.regular k A.carrier) =
      HigherFusion.BimodCatC.regular A :=
  rfl

end Regular

section Transformation

variable {C D M N : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [Category.{v} N] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [MonoidalLeftAction C N] [MonoidalRightAction D N]

/-- A natural transformation between functors that commute with both actions is a bimodule
transformation exactly if it commutes with the inverse lineators. -/
theorem isBimoduleTransformation_iff_μ {F G : M ⥤ N} [F.LeftLinear C] [F.RightLinear D]
    [G.LeftLinear C] [G.RightLinear D] (η : F ⟶ G) :
    IsBimoduleTransformation C D η ↔
      (∀ (c : C) (m : M), μₗ F c m ≫ η.app (c ⊙ₗ m) = c ⊴ₗ η.app m ≫ μₗ G c m) ∧
        ∀ (m : M) (d : D), μᵣ F m d ≫ η.app (m ⊙ᵣ d) = η.app m ⊵ᵣ d ≫ μᵣ G m d := by
  refine and_congr (forall₂_congr fun c m => ?_) (forall₂_congr fun m d => ?_)
  · constructor
    · intro h
      rw [← cancel_mono (δₗ G c m), Category.assoc, Category.assoc, ← h]
      simp
    · intro h
      rw [← cancel_mono (μₗ G c m), Category.assoc, Category.assoc, ← h]
      simp
  · constructor
    · intro h
      rw [← cancel_mono (δᵣ G m d), Category.assoc, Category.assoc, ← h]
      simp
    · intro h
      rw [← cancel_mono (μᵣ G m d), Category.assoc, Category.assoc, ← h]
      simp

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive M] [Linear k M] [Preadditive N] [Linear k N] [Canon.BimoduleCategory k C D M]
  [Canon.BimoduleCategory k C D N]

/-- The bimodule transformations in the sense of `Canon.BimoduleTransformation` between two
bimodule functors are the natural transformations that are bimodule transformations in the sense of
`TensorCat.IsBimoduleTransformation`. -/
def bimoduleTransformationEquiv (F G : Canon.BimoduleFunctor k C D M N) :
    Canon.BimoduleTransformation F G ≃
      {η : F.toFunctor ⟶ G.toFunctor // IsBimoduleTransformation C D η} where
  toFun η := ⟨η.toNatTrans, (isBimoduleTransformation_iff_μ _).2 ⟨η.left_comm, η.right_comm⟩⟩
  invFun η :=
    { toNatTrans := η.1
      left_comm := ((isBimoduleTransformation_iff_μ η.1).1 η.2).1
      right_comm := ((isBimoduleTransformation_iff_μ η.1).1 η.2).2 }
  left_inv _ := rfl
  right_inv _ := rfl

end Transformation

end Published2.Links.TensorCat
