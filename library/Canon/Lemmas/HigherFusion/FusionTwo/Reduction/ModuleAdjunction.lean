/-
Adjunctions of module transformations.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RegularEvaluation

/-!
# Adjunctions of module transformations

Whiskering with a module 2-functor on either side keeps adjunctions of module transformations,
and out of the regular module an adjunction between components at the unit lifts to one between
the module transformations.

* `HigherFusion.ModuleTwoFunctor.preAdjunction`, `HigherFusion.ModuleTwoFunctor.postAdjunction`:
  whiskered adjunctions.
* `HigherFusion.ModuleTwoFunctor.nonempty_adjunction_of_app_unit`: the lift from the unit.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

section

variable {F G : ModuleTwoFunctor A B} {θ : F ⟶ G} {φ : G ⟶ F}

/-- The components of an adjunction of module transformations. -/
def appAdjunction (adj : θ ⊣ φ) (m : M) : θ.trans.app m ⊣ φ.trans.app m where
  unit := adj.unit.1.as.app m
  counit := adj.counit.1.as.app m
  left_triangle := congrArg (fun t => t.1.as.app m) adj.left_triangle
  right_triangle := congrArg (fun t => t.1.as.app m) adj.right_triangle

/-- An adjunction of module transformations restricts along a module 2-functor. -/
def preAdjunction {A' : ModuleTwoCategory MC P} (E : ModuleTwoFunctor A' A) (adj : θ ⊣ φ) :
    preTransformation E θ ⊣ preTransformation E φ where
  unit := (preWhiskerIdIso E F).inv ≫ preModification E adj.unit ≫ (preWhiskerCompIso E θ φ).hom
  counit :=
    (preWhiskerCompIso E φ θ).inv ≫ preModification E adj.counit ≫ (preWhiskerIdIso E G).hom
  left_triangle := modification_ext fun p => by
    change leftZigzag (𝟙 _ ≫ adj.unit.1.as.app (E.obj p) ≫ 𝟙 _)
      (𝟙 _ ≫ adj.counit.1.as.app (E.obj p) ≫ 𝟙 _) = _
    erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    exact (appAdjunction adj (E.obj p)).left_triangle
  right_triangle := modification_ext fun p => by
    change rightZigzag (𝟙 _ ≫ adj.unit.1.as.app (E.obj p) ≫ 𝟙 _)
      (𝟙 _ ≫ adj.counit.1.as.app (E.obj p) ≫ 𝟙 _) = _
    erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    exact (appAdjunction adj (E.obj p)).right_triangle

/-- A module 2-functor carries an adjunction of module transformations to one. -/
def postAdjunction (adj : θ ⊣ φ) (H : ModuleTwoFunctor B D) :
    postTransformation θ H ⊣ postTransformation φ H where
  unit := (postWhiskerIdIso F H).inv ≫ postModification adj.unit H ≫
    (postWhiskerCompIso θ φ H).hom
  counit := (postWhiskerCompIso φ θ H).inv ≫ postModification adj.counit H ≫
    (postWhiskerIdIso G H).hom
  left_triangle := modification_ext fun m =>
    (H.toPseudofunctor.mapAdjunction (appAdjunction adj m)).left_triangle
  right_triangle := modification_ext fun m =>
    (H.toPseudofunctor.mapAdjunction (appAdjunction adj m)).right_triangle

end

section Regular

variable {F G : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B} (θ : F ⟶ G) (φ : G ⟶ F)

/-- Out of the regular module an adjunction between components at the unit lifts. -/
theorem nonempty_adjunction_of_app_unit
    (adj : θ.trans.app MC.tensorUnit.unit ⊣ φ.trans.app MC.tensorUnit.unit) :
    Nonempty (θ ⊣ φ) := by
  let I := MC.tensorUnit.unit
  obtain ⟨η, hη⟩ := (evalFunctor F F I).map_surjective (X := 𝟙 F) (Y := θ ≫ φ) adj.unit
  obtain ⟨ε, hε⟩ := (evalFunctor G G I).map_surjective (X := φ ≫ θ) (Y := 𝟙 G) adj.counit
  refine ⟨⟨η, ε, (evalFunctor F G I).map_injective ?_, (evalFunctor G F I).map_injective ?_⟩⟩
  · have h := adj.left_triangle
    rw [← hη, ← hε] at h
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso] at h ⊢
    exact h
  · have h := adj.right_triangle
    rw [← hη, ← hε] at h
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso] at h ⊢
    exact h

end Regular

end HigherFusion.ModuleTwoFunctor
