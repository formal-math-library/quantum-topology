/-
The action on a crossed category with a twisted associativity constraint.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Translations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The twisted action

* `FurtherTheory.CrossedTwist.compositionIso`: the rescaled composition of translations.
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

attribute [local instance] additive

variable (ω) in
/-- The rescaled composition of two translations. -/
def compositionIso (g h : G) : S.action.F h ⋙ S.action.F g ≅ S.action.F (g * h) :=
  NatIso.ofComponents (fun X => (S.action.γ g h).app X ≪≫ (S.action.F (g * h)).mapIso
      (Twist.scaleIso S.grading.proj S.grading.degrees (Grading.proj_comp_proj S.grading)
        (Grading.sum_degrees_proj S.grading) (fun l => (compScalar ω g h l)⁻¹) X))
    (fun {X Y} f => by
      simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Twist.scaleIso,
        Category.assoc]
      rw [← Category.assoc, (S.action.γ g h).hom.naturality f, Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, Twist.scale_naturality S.grading.proj
          S.grading.degrees (Grading.proj_naturality S.grading)
          (Grading.proj_comp_proj S.grading) (Grading.sum_degrees_proj S.grading)])

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem compositionIso_hom_of_mem (g h : G) {l : G} {X : C} (hX : S.grading.component l X) :
    (compositionIso S ω g h).hom.app X =
      (((compScalar ω g h l)⁻¹ : kˣ) : k) • (S.action.γ g h).hom.app X := by
  simp only [compositionIso, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Twist.scaleIso, scale_of_mem S.grading _ hX, S.map_smul (g * h),
    CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem compositionIso_inv_of_mem (g h : G) {l : G} {X : C} (hX : S.grading.component l X) :
    (compositionIso S ω g h).inv.app X =
      ((compScalar ω g h l : kˣ) : k) • (S.action.γ g h).inv.app X := by
  simp only [compositionIso, NatIso.ofComponents_inv_app, Iso.trans_inv, Iso.app_inv,
    Functor.mapIso_inv, Twist.scaleIso, scale_of_mem S.grading _ hX, S.map_smul (g * h),
    CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp, inv_inv]

variable (hω : IsNormalizedMulCocycle₃ ω)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hω in
theorem compositionIso_unit (g h : G) :
    (ε (S.action.F g) ≫ (S.action.F g).map (ε (S.action.F h))) ≫
        (compositionIso S ω g h).hom.app (𝟙_ C) = ε (S.action.F (g * h)) := by
  rw [compositionIso_hom_of_mem S g h S.grading.unit_mem, compScalar_one hω, inv_one,
    Units.val_one, one_smul]
  have e := NatTrans.IsMonoidal.unit (τ := (S.action.γ g h).hom)
  rwa [comp_ε] at e

include hω in
theorem compositionIso_tensor (g h : G) (X Y : C) :
    ((tensorIso S ω g ((S.action.F h).obj X) ((S.action.F h).obj Y)).hom ≫
        (S.action.F g).map (tensorIso S ω h X Y).hom) ≫
      (compositionIso S ω g h).hom.app (X ⊗ Y) =
    ((compositionIso S ω g h).hom.app X ⊗ₘ (compositionIso S ω g h).hom.app Y) ≫
      (tensorIso S ω (g * h) X Y).hom := by
  let T := S.action.F h ⋙ S.action.F g
  let u := fun X Y : C => ((tensorIso S ω g ((S.action.F h).obj X) ((S.action.F h).obj Y)).hom ≫
      (S.action.F g).map (tensorIso S ω h X Y).hom) ≫ (compositionIso S ω g h).hom.app (X ⊗ Y)
  let v := fun X Y : C =>
    ((compositionIso S ω g h).hom.app X ⊗ₘ (compositionIso S ω g h).hom.app Y) ≫
      (tensorIso S ω (g * h) X Y).hom
  change u X Y = v X Y
  have nat : ∀ {A B X Y : C} (f : A ⟶ X) (f' : B ⟶ Y), u A B = v A B →
      (T.map f ⊗ₘ T.map f') ≫ u X Y = (T.map f ⊗ₘ T.map f') ≫ v X Y := by
    intro A B X Y f f' e
    have hu : (T.map f ⊗ₘ T.map f') ≫ u X Y =
        u A B ≫ (S.action.F (g * h)).map (f ⊗ₘ f') := by
      simp only [u, T, Functor.comp_map, Category.assoc]
      rw [reassoc_of% tensorIso_natural S g ((S.action.F h).map f) ((S.action.F h).map f'),
        ← Functor.map_comp_assoc, tensorIso_natural, Functor.map_comp_assoc,
        ← Functor.comp_map, (compositionIso S ω g h).hom.naturality]
    have hv : (T.map f ⊗ₘ T.map f') ≫ v X Y =
        v A B ≫ (S.action.F (g * h)).map (f ⊗ₘ f') := by
      simp only [v, T, Category.assoc]
      rw [tensorHom_comp_tensorHom_assoc, (compositionIso S ω g h).hom.naturality,
        (compositionIso S ω g h).hom.naturality, ← tensorHom_comp_tensorHom_assoc,
        tensorIso_natural]
    rw [hu, hv, e]
  refine map_hom_ext S.grading (T ⋙ tensorRight (T.obj Y)) fun a A f hA => ?_
  change T.map f ▷ T.obj Y ≫ _ = T.map f ▷ T.obj Y ≫ _
  rw [← tensorHom_id, ← T.map_id]
  refine nat f (𝟙 Y) ?_
  refine map_hom_ext S.grading (T ⋙ tensorLeft (T.obj A)) fun b B f' hB => ?_
  change T.obj A ◁ T.map f' ≫ _ = T.obj A ◁ T.map f' ≫ _
  rw [← id_tensorHom, ← T.map_id]
  refine nat (𝟙 A) f' ?_
  simp only [u, v, tensorIso_of_mem S g (S.map_component h a A hA) (S.map_component h b B hB),
    tensorIso_of_mem S h hA hB, tensorIso_of_mem S (g * h) hA hB,
    compositionIso_hom_of_mem S g h hA, compositionIso_hom_of_mem S g h hB,
    compositionIso_hom_of_mem S g h (S.grading.tensor_mem hA hB), S.map_smul g,
    Twist.smul_tensorHom, Twist.tensorHom_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  have e := NatTrans.IsMonoidal.tensor (τ := (S.action.γ g h).hom) A B
  rw [comp_μ] at e
  rw [e]
  congr 1
  simp only [← Units.val_mul]
  refine congrArg Units.val (Additive.ofMul.injective ?_)
  have e' := congrArg Additive.ofMul (compScalar_tensor hω g h a b)
  simp only [ofMul_mul, ofMul_inv] at e' ⊢
  linear_combination (norm := abel) e'

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hω in
theorem compositionIso_assoc (g h l : G) (X : C) :
    (compositionIso S ω g h).hom.app ((S.action.F l).obj X) ≫
        (compositionIso S ω (g * h) l).hom.app X =
      (S.action.F g).map ((compositionIso S ω h l).hom.app X) ≫
        (compositionIso S ω g (h * l)).hom.app X ≫
          eqToHom (congrArg (fun m => (S.action.F m).obj X) (mul_assoc g h l).symm) := by
  refine map_hom_ext S.grading (S.action.F l ⋙ S.action.F h ⋙ S.action.F g) fun a A f hA => ?_
  have n₁ := (compositionIso S ω g h).hom.naturality ((S.action.F l).map f)
  have n₂ := (compositionIso S ω (g * h) l).hom.naturality f
  have n₃ := (compositionIso S ω h l).hom.naturality f
  have n₄ := (compositionIso S ω g (h * l)).hom.naturality f
  have n₅ : ∀ {m m' : G} (e : m = m'), (S.action.F m).map f ≫
      eqToHom (congrArg (fun n => (S.action.F n).obj X) e) =
      eqToHom (congrArg (fun n => (S.action.F n).obj A) e) ≫ (S.action.F m').map f := by
    rintro m _ rfl
    simp
  simp only [Functor.comp_map] at n₁ n₂ n₃ n₄ ⊢
  rw [reassoc_of% n₁, n₂, ← Functor.map_comp_assoc, n₃, Functor.map_comp_assoc, reassoc_of% n₄,
    n₅ (mul_assoc g h l).symm, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [compositionIso_hom_of_mem S g h (S.map_component l a A hA),
    compositionIso_hom_of_mem S (g * h) l hA, compositionIso_hom_of_mem S h l hA,
    compositionIso_hom_of_mem S g (h * l) hA]
  simp only [S.map_smul g, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [S.action.assoc g h l A]
  congr 1
  simp only [← Units.val_mul]
  refine congrArg Units.val (Additive.ofMul.injective ?_)
  have e := congrArg Additive.ofMul (compScalar_assoc hω g h l a)
  simp only [ofMul_mul, ofMul_inv] at e ⊢
  linear_combination (norm := abel) -e

/-- The category of the twist. -/
abbrev Twisted : Type u := (S.grading.Twist ω hω.1).1

/-- The rescaled monoidal structure of a translation. -/
@[instance_reducible]
def translationMonoidal (g : G) :
    (show Twisted S hω ⥤ Twisted S hω from S.action.F g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (F := show Twisted S hω ⥤ Twisted S hω from S.action.F g)
    { εIso := Functor.Monoidal.εIso (S.action.F g)
      μIso := fun (X Y : C) => tensorIso S ω g X Y
      μIso_hom_natural_left := fun {X Y : C} (f : X ⟶ Y) (Z : C) => by
        change (S.action.F g).map f ▷ (S.action.F g).obj Z ≫ (tensorIso S ω g Y Z).hom =
          (tensorIso S ω g X Z).hom ≫ (S.action.F g).map (f ▷ Z)
        rw [← tensorHom_id, ← tensorHom_id, ← (S.action.F g).map_id, tensorIso_natural]
      μIso_hom_natural_right := fun {X Y : C} (Z : C) (f : X ⟶ Y) => by
        change (S.action.F g).obj Z ◁ (S.action.F g).map f ≫ (tensorIso S ω g Z Y).hom =
          (tensorIso S ω g Z X).hom ≫ (S.action.F g).map (Z ◁ f)
        rw [← id_tensorHom, ← id_tensorHom, ← (S.action.F g).map_id, tensorIso_natural]
      associativity := fun X Y Z => tensorIso_assoc S hω g X Y Z
      left_unitality := fun X => tensorIso_left_unit S hω g X
      right_unitality := fun X => tensorIso_right_unit S hω g X }

/-- The **action on the twisted category**: the same functors, with rescaled tensor structures
and compositions. -/
def twistAction : GroupAction G (Twisted S hω) where
  F g := S.action.F g
  monoidal g := translationMonoidal S hω g
  isEquivalence g := S.action.isEquivalence g
  γ g h := compositionIso S ω g h
  γ_monoidal g h := by
    refine @NatTrans.IsMonoidal.mk (Twisted S hω) _ _ (Twisted S hω) _ _
      (show Twisted S hω ⥤ Twisted S hω from S.action.F h ⋙ S.action.F g)
      (show Twisted S hω ⥤ Twisted S hω from S.action.F (g * h)) _
      (@Functor.LaxMonoidal.comp (Twisted S hω) _ _ (Twisted S hω) _ _ (Twisted S hω) _ _
        (show Twisted S hω ⥤ Twisted S hω from S.action.F h)
        (show Twisted S hω ⥤ Twisted S hω from S.action.F g)
        (translationMonoidal S hω h).toLaxMonoidal
        (translationMonoidal S hω g).toLaxMonoidal)
      (translationMonoidal S hω (g * h)).toLaxMonoidal ?_ ?_
    · exact compositionIso_unit S hω g h
    · exact fun (X Y : C) => compositionIso_tensor S hω g h X Y
  assoc g h l X := compositionIso_assoc S hω g h l X

end FurtherTheory.CrossedTwist

end
