/-
The translations of a crossed category after a twist of the associativity constraint.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Homogeneous
import Canon.Lemmas.FurtherTheory.CrossedTwist.Scalars
import Canon.TensorCat.GCrossed
import Mathlib.Tactic.LinearCombination

/-!
# Translations of a twisted crossed category

The tensor structure of the translation by `g` is rescaled on degrees `h`, `l` by
`tensorScalar ω g h l`, the inverse composition of two translations on degree `l` by
`compScalar ω g h l`.

* `FurtherTheory.CrossedTwist.translationMonoidal`: the monoidal structure for the twisted
  constraints.
* `FurtherTheory.CrossedTwist.twistAction`: the action on the twisted category.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory MonoidalCategory groupCohomology TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (S : BraidedGCrossed k G C) {ω : G → G → G → kˣ}

omit [DecidableEq G] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A translation is additive. -/
theorem additive (g : G) : (S.action.F g).Additive := ⟨fun {_ _ f f'} => S.map_add g f f'⟩

attribute [local instance] additive

variable (ω) in
/-- The rescaled tensor structure of a translation. -/
def tensorIso (g : G) (X Y : C) :
    (S.action.F g).obj X ⊗ (S.action.F g).obj Y ≅ (S.action.F g).obj (X ⊗ Y) :=
  Functor.Monoidal.μIso (S.action.F g) X Y ≪≫
    (S.action.F g).mapIso (Twist.scale₂Iso S.grading.proj S.grading.degrees
      (Grading.proj_comp_proj S.grading) (Grading.sum_degrees_proj S.grading)
      (fun a b => tensorScalar ω g a b) X Y)

omit [MonoidalLinear k C] in
theorem tensorIso_natural (g : G) {X Y X' Y' : C} (f : X ⟶ X') (f' : Y ⟶ Y') :
    ((S.action.F g).map f ⊗ₘ (S.action.F g).map f') ≫ (tensorIso S ω g X' Y').hom =
      (tensorIso S ω g X Y).hom ≫ (S.action.F g).map (f ⊗ₘ f') := by
  simp only [tensorIso, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
    Twist.scale₂Iso, Category.assoc, μ_natural_assoc, ← Functor.map_comp]
  rw [Twist.tensorHom_comp_scale₂_comm S.grading.proj S.grading.degrees
    (Grading.proj_naturality S.grading) (Grading.proj_comp_proj S.grading)
    (Grading.sum_degrees_proj S.grading) _ f f']

theorem tensorIso_of_mem (g : G) {a b : G} {A B : C} (hA : S.grading.component a A)
    (hB : S.grading.component b B) :
    (tensorIso S ω g A B).hom = ((tensorScalar ω g a b : kˣ) : k) • μ (S.action.F g) A B := by
  simp only [tensorIso, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
    Twist.scale₂Iso, scale₂_of_mem S.grading _ hA hB, S.map_smul g, CategoryTheory.Functor.map_id,
    Linear.comp_smul, Category.comp_id]

theorem tensorIso_inv_of_mem (g : G) {a b : G} {A B : C} (hA : S.grading.component a A)
    (hB : S.grading.component b B) :
    (tensorIso S ω g A B).inv =
      (((tensorScalar ω g a b)⁻¹ : kˣ) : k) • δ (S.action.F g) A B := by
  simp only [tensorIso, Iso.trans_inv, Functor.Monoidal.μIso_inv, Functor.mapIso_inv,
    Twist.scale₂Iso, scale₂_of_mem S.grading _ hA hB, S.map_smul g, CategoryTheory.Functor.map_id,
    Linear.smul_comp, Category.id_comp]

variable (hω : IsNormalizedMulCocycle₃ ω)

include hω in
theorem tensorIso_assoc_of_mem (g : G) {a b c : G} {A B D : C} (hA : S.grading.component a A)
    (hB : S.grading.component b B) (hD : S.grading.component c D) :
    (tensorIso S ω g A B).hom ▷ (S.action.F g).obj D ≫ (tensorIso S ω g (A ⊗ B) D).hom ≫
        (S.action.F g).map (S.grading.twistAssociator ω A B D).hom =
      (S.grading.twistAssociator ω ((S.action.F g).obj A) ((S.action.F g).obj B)
          ((S.action.F g).obj D)).hom ≫
        (S.action.F g).obj A ◁ (tensorIso S ω g B D).hom ≫
          (tensorIso S ω g A (B ⊗ D)).hom := by
  rw [tensorIso_of_mem S g hA hB, tensorIso_of_mem S g (S.grading.tensor_mem hA hB) hD,
    tensorIso_of_mem S g hB hD, tensorIso_of_mem S g hA (S.grading.tensor_mem hB hD),
    Grading.twistAssociator_hom_of_mem S.grading ω hA hB hD,
    Grading.twistAssociator_hom_of_mem S.grading ω (S.map_component g a A hA)
      (S.map_component g b B hB) (S.map_component g c D hD)]
  simp only [S.map_smul g, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [Functor.LaxMonoidal.associativity (S.action.F g) A B D]
  congr 1
  have e := congrArg Units.val (tensorScalar_assoc hω g a b c)
  simp only [Units.val_mul] at e
  linear_combination e

include hω in
theorem tensorIso_assoc (g : G) (X Y Z : C) :
    (tensorIso S ω g X Y).hom ▷ (S.action.F g).obj Z ≫ (tensorIso S ω g (X ⊗ Y) Z).hom ≫
        (S.action.F g).map (S.grading.twistAssociator ω X Y Z).hom =
      (S.grading.twistAssociator ω ((S.action.F g).obj X) ((S.action.F g).obj Y)
          ((S.action.F g).obj Z)).hom ≫
        (S.action.F g).obj X ◁ (tensorIso S ω g Y Z).hom ≫
          (tensorIso S ω g X (Y ⊗ Z)).hom := by
  let T := S.action.F g
  let u := fun X Y Z : C => (tensorIso S ω g X Y).hom ▷ T.obj Z ≫
    (tensorIso S ω g (X ⊗ Y) Z).hom ≫ T.map (S.grading.twistAssociator ω X Y Z).hom
  let v := fun X Y Z : C => (S.grading.twistAssociator ω (T.obj X) (T.obj Y) (T.obj Z)).hom ≫
    T.obj X ◁ (tensorIso S ω g Y Z).hom ≫ (tensorIso S ω g X (Y ⊗ Z)).hom
  change u X Y Z = v X Y Z
  have nat : ∀ {A B D X Y Z : C} (f : A ⟶ X) (f' : B ⟶ Y) (f'' : D ⟶ Z),
      u A B D = v A B D →
      ((T.map f ⊗ₘ T.map f') ⊗ₘ T.map f'') ≫ u X Y Z =
        ((T.map f ⊗ₘ T.map f') ⊗ₘ T.map f'') ≫ v X Y Z := by
    intro A B D X Y Z f f' f'' h
    have n₁ := (S.grading.twistMonoidal ω hω.1).associator_naturality f f' f''
    have n₂ := (S.grading.twistMonoidal ω hω.1).associator_naturality (T.map f) (T.map f')
      (T.map f'')
    change ((f ⊗ₘ f') ⊗ₘ f'') ≫ (S.grading.twistAssociator ω X Y Z).hom =
      (S.grading.twistAssociator ω A B D).hom ≫ (f ⊗ₘ (f' ⊗ₘ f'')) at n₁
    change ((T.map f ⊗ₘ T.map f') ⊗ₘ T.map f'') ≫ (S.grading.twistAssociator ω _ _ _).hom =
      (S.grading.twistAssociator ω _ _ _).hom ≫ (T.map f ⊗ₘ (T.map f' ⊗ₘ T.map f'')) at n₂
    have hu : ((T.map f ⊗ₘ T.map f') ⊗ₘ T.map f'') ≫ u X Y Z =
        u A B D ≫ T.map (f ⊗ₘ (f' ⊗ₘ f'')) := by
      simp only [u, Category.assoc]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorIso_natural, Category.comp_id]
      conv_lhs => rw [← Category.id_comp (T.map f''), ← tensorHom_comp_tensorHom, tensorHom_id,
        Category.assoc, reassoc_of% tensorIso_natural S g (f ⊗ₘ f') f'', ← Functor.map_comp, n₁,
        Functor.map_comp]
    have hv : ((T.map f ⊗ₘ T.map f') ⊗ₘ T.map f'') ≫ v X Y Z =
        v A B D ≫ T.map (f ⊗ₘ (f' ⊗ₘ f'')) := by
      simp only [v, Category.assoc]
      rw [reassoc_of% n₂, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorIso_natural,
        Category.comp_id]
      conv_lhs => rw [← Category.id_comp (T.map f), ← tensorHom_comp_tensorHom, id_tensorHom,
        Category.assoc, tensorIso_natural S g f (f' ⊗ₘ f'')]
    rw [hu, hv, h]
  refine map_hom_ext S.grading (T ⋙ tensorRight (T.obj Y) ⋙ tensorRight (T.obj Z))
    fun a A f hA => ?_
  change (T.map f ▷ T.obj Y) ▷ T.obj Z ≫ _ = (T.map f ▷ T.obj Y) ▷ T.obj Z ≫ _
  rw [← tensorHom_id, ← tensorHom_id, ← T.map_id, ← T.map_id]
  refine nat f (𝟙 Y) (𝟙 Z) ?_
  refine map_hom_ext S.grading (T ⋙ tensorLeft (T.obj A) ⋙ tensorRight (T.obj Z))
    fun b B f' hB => ?_
  change (T.obj A ◁ T.map f') ▷ T.obj Z ≫ _ = (T.obj A ◁ T.map f') ▷ T.obj Z ≫ _
  rw [← tensorHom_id, ← id_tensorHom, ← T.map_id, ← T.map_id]
  refine nat (𝟙 A) f' (𝟙 Z) ?_
  refine map_hom_ext S.grading (T ⋙ tensorLeft (T.obj A ⊗ T.obj B)) fun c D f'' hD => ?_
  change (T.obj A ⊗ T.obj B) ◁ T.map f'' ≫ _ = (T.obj A ⊗ T.obj B) ◁ T.map f'' ≫ _
  rw [← id_tensorHom, ← id_tensorHom_id, ← T.map_id, ← T.map_id]
  exact nat (𝟙 A) (𝟙 B) f'' (tensorIso_assoc_of_mem S hω g hA hB hD)

include hω in
theorem tensorIso_left_unit (g : G) (X : C) :
    (S.grading.twistLeftUnitor ω ((S.action.F g).obj X)).hom =
      (Functor.Monoidal.εIso (S.action.F g)).hom ▷ (S.action.F g).obj X ≫
        (tensorIso S ω g (𝟙_ C) X).hom ≫
          (S.action.F g).map (S.grading.twistLeftUnitor ω X).hom := by
  have h : ∀ a, ω 1 1 a = 1 := fun a => hω.map_one_fst 1 a
  have hs : ∀ Y, (S.grading.twistLeftUnitor ω Y).hom = (λ_ Y).hom := fun Y => by
    change (λ_ Y).hom ≫ Twist.scale S.grading.proj S.grading.degrees _ Y = _
    rw [Twist.scale_eq_id S.grading.proj S.grading.degrees (Grading.sum_degrees_proj S.grading) _
      fun a => by simp [h], Category.comp_id]
  rw [hs, hs]
  refine map_hom_ext S.grading (S.action.F g ⋙ tensorLeft (𝟙_ C)) fun a A f hA => ?_
  change 𝟙_ C ◁ (S.action.F g).map f ≫ _ = 𝟙_ C ◁ (S.action.F g).map f ≫
    ε (S.action.F g) ▷ (S.action.F g).obj X ≫ _
  rw [leftUnitor_naturality, whisker_exchange_assoc, ← id_tensorHom]
  rw [← CategoryTheory.Functor.map_id, reassoc_of% tensorIso_natural S g (𝟙 (𝟙_ C)) f,
    ← Functor.map_comp, id_tensorHom, leftUnitor_naturality, Functor.map_comp,
    tensorIso_of_mem S g S.grading.unit_mem hA, tensorScalar_one_left hω, Units.val_one, one_smul]
  rw [Functor.LaxMonoidal.left_unitality (S.action.F g) A]
  simp

include hω in
theorem tensorIso_right_unit (g : G) (X : C) :
    (S.grading.twistRightUnitor ω ((S.action.F g).obj X)).hom =
      (S.action.F g).obj X ◁ (Functor.Monoidal.εIso (S.action.F g)).hom ≫
        (tensorIso S ω g X (𝟙_ C)).hom ≫
          (S.action.F g).map (S.grading.twistRightUnitor ω X).hom := by
  have h : ∀ a, ω a 1 1 = 1 := fun a => hω.2 a 1
  have hs : ∀ Y, (S.grading.twistRightUnitor ω Y).hom = (ρ_ Y).hom := fun Y => by
    change (ρ_ Y).hom ≫ Twist.scale S.grading.proj S.grading.degrees _ Y = _
    rw [Twist.scale_eq_id S.grading.proj S.grading.degrees (Grading.sum_degrees_proj S.grading) _
      fun a => by simp [h], Category.comp_id]
  rw [hs, hs]
  refine map_hom_ext S.grading (S.action.F g ⋙ tensorRight (𝟙_ C)) fun a A f hA => ?_
  change (S.action.F g).map f ▷ 𝟙_ C ≫ _ = (S.action.F g).map f ▷ 𝟙_ C ≫
    (S.action.F g).obj X ◁ ε (S.action.F g) ≫ _
  rw [rightUnitor_naturality, ← whisker_exchange_assoc, ← tensorHom_id]
  rw [← CategoryTheory.Functor.map_id, reassoc_of% tensorIso_natural S g f (𝟙 (𝟙_ C)),
    ← Functor.map_comp, tensorHom_id, rightUnitor_naturality, Functor.map_comp,
    tensorIso_of_mem S g hA S.grading.unit_mem, tensorScalar_one_right hω, Units.val_one, one_smul]
  rw [Functor.LaxMonoidal.right_unitality (S.action.F g) A]
  simp

end FurtherTheory.CrossedTwist

end
