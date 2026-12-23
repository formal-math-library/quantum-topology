import Canon.Lemmas.SharedLemmasB.PresentableBimoduleFunctors
import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Bimodule functors: two sets of definitions

A bimodule category in the sense of `TensorCat.BimoduleCategory` is a category with two actions that
commute up to a coherent isomorphism. `Canon.BimoduleCategory` asks moreover that both actions be
right exact linear in each variable, and this is the only difference. Between bimodule categories of
the second kind, over a field, the bimodule functors `Canon.BimoduleFunctor` and
`TensorCat.BimoduleFunctor` are the same functors with the same lineators. Their transformations,
identities and composites agree too.

## Main results

* `Published.Links.BimoduleFunctor.bimoduleCategoryEquiv`: bimodule categories.
* `Published.Links.BimoduleFunctor.equiv`: bimodule functors, with
  `Published.Links.BimoduleFunctor.equiv_apply`, `Published.Links.BimoduleFunctor.equiv_id` and
  `Published.Links.BimoduleFunctor.equiv_comp`.
* `Published.Links.BimoduleFunctor.equivalence`: the categories of bimodule functors.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace Published.Links.BimoduleFunctor

/-- The functors `Canon.IsRightExactLinear` are the functors `TensorCat.IsRightExactLinear`. -/
theorem isRightExactLinear_iff {k : Type w} [Field k] {M N : Type u} [Category.{v} M]
    [Preadditive M] [Linear k M] [Category.{v} N] [Preadditive N] [Linear k N] {F : M ⥤ N} :
    Canon.IsRightExactLinear k F ↔ TensorCat.IsRightExactLinear k F :=
  ⟨fun h => ⟨h.additive, h.linear, h.preservesFiniteColimits⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

variable (k : Type w) [Field k] (C D M N P : Type u)
  [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- The bimodule categories `Canon.BimoduleCategory` are the bimodule categories
`TensorCat.BimoduleCategory` whose two actions are right exact linear in each variable. -/
def bimoduleCategoryEquiv : Canon.BimoduleCategory k C D M ≃
    {_B : TensorCat.BimoduleCategory C D M //
      TensorCat.IsRightExactBilinear k (MonoidalLeftAction.curriedAction C M) ∧
      TensorCat.IsRightExactBilinear k (MonoidalRightAction.curriedAction D M)} where
  toFun B :=
    ⟨{middleAssocIso := B.middle
      middleAssocIso_hom_naturality {c c' m m' d d'} f g h := by
        simp only [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
          MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
          Category.assoc]
        rw [B.middle_naturality_right, reassoc_of% (B.middle_naturality c' g d),
          reassoc_of% (B.middle_naturality_left f m d)]
      pentagon_left c c' m d := (B.pentagon_left c c' m d).symm
      pentagon_right := B.pentagon_right
      triangle_left := B.triangle_left
      triangle_right := B.triangle_right},
      ⟨fun c => isRightExactLinear_iff.1 (B.left_actionLeft c),
        fun m => isRightExactLinear_iff.1 (B.left_actionRight m)⟩,
      ⟨fun d => isRightExactLinear_iff.1 (B.right_actionRight d),
        fun m => isRightExactLinear_iff.1 (B.right_actionLeft m)⟩⟩
  invFun B :=
    { left_actionLeft c := isRightExactLinear_iff.2 (B.2.1.1 c)
      left_actionRight m := isRightExactLinear_iff.2 (B.2.1.2 m)
      right_actionRight d := isRightExactLinear_iff.2 (B.2.2.1 d)
      right_actionLeft m := isRightExactLinear_iff.2 (B.2.2.2 m)
      middle := B.1.middleAssocIso
      middle_naturality_left f m d := by
        simpa using B.1.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
      middle_naturality c _ _ g d := by
        simpa using B.1.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)
      middle_naturality_right c m _ _ h := by
        simpa using B.1.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h
      pentagon_left c c' m d := (B.1.pentagon_left c c' m d).symm
      pentagon_right := B.1.pentagon_right
      triangle_left := B.1.triangle_left
      triangle_right := B.1.triangle_right }
  left_inv _ := rfl
  right_inv _ := rfl

variable [Canon.BimoduleCategory k C D M]
  [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [Canon.BimoduleCategory k C D N]
  [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P] [MonoidalRightAction D P]
  [Canon.BimoduleCategory k C D P]

/-- The bimodule category `TensorCat.BimoduleCategory` that underlies a bimodule category
`Canon.BimoduleCategory`. -/
abbrev bimoduleCategory : TensorCat.BimoduleCategory C D M :=
  (bimoduleCategoryEquiv k C D M inferInstance).1

/-- **Bimodule functors.** The bimodule functors `Canon.BimoduleFunctor` between two bimodule
categories are the bimodule functors `TensorCat.BimoduleFunctor`. -/
def equiv : Canon.BimoduleFunctor k C D M N ≃
    letI := bimoduleCategory k C D M
    letI := bimoduleCategory k C D N
    TensorCat.BimoduleFunctor k C D M N :=
  letI := bimoduleCategory k C D M
  letI := bimoduleCategory k C D N
  { toFun F :=
      { toFunctor := F.toFunctor
        leftLinear := F.leftLinear
        rightLinear := F.rightLinear
        isRightExactLinear := isRightExactLinear_iff.1 F.rightExactLinear
        middle := fun c m d =>
          (SharedLemmasB.lineator_middle_iff F.toFunctor c m d _ _).2 (F.μ_middle c m d) }
    invFun F :=
      { toFunctor := F.toFunctor
        rightExactLinear := isRightExactLinear_iff.2 F.isRightExactLinear
        leftLinear := F.leftLinear
        rightLinear := F.rightLinear
        μ_middle := fun c m d =>
          (SharedLemmasB.lineator_middle_iff F.toFunctor c m d _ _).1 (F.middle c m d) }
    left_inv _ := rfl
    right_inv _ := rfl }

/-- The identity of `Canon.BimoduleFunctor` is the identity of `TensorCat.BimoduleFunctor`. -/
theorem equiv_id : equiv k C D M M (.id k C D M) =
    letI := bimoduleCategory k C D M
    TensorCat.BimoduleFunctor.id k C D M :=
  rfl

variable {C D M N P}

/-- A bimodule functor `Canon.BimoduleFunctor` and the corresponding bimodule functor
`TensorCat.BimoduleFunctor` have the same underlying functor and the same lineators for the left
action and for the right action. -/
theorem equiv_apply (F : Canon.BimoduleFunctor k C D M N) :
    letI := bimoduleCategory k C D M
    letI := bimoduleCategory k C D N
    (⟨(equiv k C D M N F).toFunctor, (equiv k C D M N F).leftLinear,
      (equiv k C D M N F).rightLinear⟩ : (G : M ⥤ N) × G.LeftLinear C × G.RightLinear D) =
      ⟨F.toFunctor, F.leftLinear, F.rightLinear⟩ :=
  rfl

/-- The composites of `Canon.BimoduleFunctor` are the composites of
`TensorCat.BimoduleFunctor`. -/
theorem equiv_comp (F : Canon.BimoduleFunctor k C D M N) (G : Canon.BimoduleFunctor k C D N P) :
    equiv k C D M P (F.comp G) =
      letI := bimoduleCategory k C D M
      letI := bimoduleCategory k C D N
      letI := bimoduleCategory k C D P
      (equiv k C D M N F).comp (equiv k C D N P G) :=
  rfl

/-- A natural transformation commutes with the lineators of two bimodule functors exactly when it
commutes with their inverses. -/
theorem isBimoduleTransformation_iff {F G : Canon.BimoduleFunctor k C D M N}
    (η : F.toFunctor ⟶ G.toFunctor) :
    TensorCat.IsBimoduleTransformation C D η ↔
      (∀ (c : C) (m : M), μₗ F.toFunctor c m ≫ η.app (c ⊙ₗ m) =
        c ⊴ₗ η.app m ≫ μₗ G.toFunctor c m) ∧
      ∀ (m : M) (d : D), μᵣ F.toFunctor m d ≫ η.app (m ⊙ᵣ d) =
        η.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d := by
  refine and_congr (forall₂_congr fun c m => ?_) (forall₂_congr fun m d => ?_)
  · rw [eq_comm (b := _ ≫ μₗ G.toFunctor c m)]
    exact (Functor.LeftLinear.μₗIso F.toFunctor c m).inv_comp_eq.trans
      (by rw [← Category.assoc]; exact (Functor.LeftLinear.μₗIso G.toFunctor c m).eq_comp_inv)
  · rw [eq_comm (b := _ ≫ μᵣ G.toFunctor m d)]
    exact (Functor.RightLinear.μᵣIso F.toFunctor m d).inv_comp_eq.trans
      (by rw [← Category.assoc]; exact (Functor.RightLinear.μᵣIso G.toFunctor m d).eq_comp_inv)

variable (C D M N)

/-- The category of bimodule functors `Canon.BimoduleFunctor` is isomorphic to the category of
bimodule functors `TensorCat.BimoduleFunctor`: the isomorphism is
`Published.Links.BimoduleFunctor.equiv` on objects and keeps the natural transformations. -/
def equivalence : Canon.BimoduleFunctor k C D M N ≌
    letI := bimoduleCategory k C D M
    letI := bimoduleCategory k C D N
    TensorCat.BimoduleFunctor k C D M N :=
  letI := bimoduleCategory k C D M
  letI := bimoduleCategory k C D N
  { functor :=
      { obj := equiv k C D M N
        map η := ⟨η.toNatTrans, (isBimoduleTransformation_iff k _).2 ⟨η.left_comm, η.right_comm⟩⟩ }
    inverse :=
      { obj := (equiv k C D M N).symm
        map {F G} η :=
          have h := (isBimoduleTransformation_iff k (F := (equiv k C D M N).symm F)
            (G := (equiv k C D M N).symm G) η.1).1 η.2
          { toNatTrans := η.1
            left_comm := h.1
            right_comm := h.2 } }
    unitIso := Iso.refl _
    counitIso := Iso.refl _
    functor_unitIso_comp _ := Category.comp_id _ }

end Published.Links.BimoduleFunctor
