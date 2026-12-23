/-
The twist of a braided crossed category by a normalised cocycle.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Action
import Canon.Lemmas.TensorCat.TwistRigid
import Canon.TensorCat.Gauging.CrossedFunctor

/-!
# The twisted crossed category

* `FurtherTheory.CrossedTwist.twistCrossed`: the same grading, translations and crossed
  braiding, the associativity constraint multiplied by the cocycle, the structures of the
  translations rescaled accordingly.
* `FurtherTheory.CrossedTwist.isFusion_twisted`: it is fusion when the given category is.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory MonoidalCategory groupCohomology TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (S : BraidedGCrossed k G C) {ω : G → G → G → kˣ}
  (hω : IsNormalizedMulCocycle₃ ω)

attribute [local instance] additive

include hω in
theorem twisted_hexagon_forward (g : G) (X : C) (hX : S.grading.component g X) (Y Z : C) :
    (S.grading.twistAssociator ω X Y Z).hom ≫ (S.braiding g X hX (Y ⊗ Z)).hom ≫
        (tensorIso S ω g Y Z).inv ▷ X ≫
          (S.grading.twistAssociator ω ((S.action.F g).obj Y) ((S.action.F g).obj Z) X).hom =
      (S.braiding g X hX Y).hom ▷ Z ≫
        (S.grading.twistAssociator ω ((S.action.F g).obj Y) X Z).hom ≫
          (S.action.F g).obj Y ◁ (S.braiding g X hX Z).hom := by
  let T := S.action.F g
  let u := fun Y Z : C => (S.grading.twistAssociator ω X Y Z).hom ≫
    (S.braiding g X hX (Y ⊗ Z)).hom ≫ (tensorIso S ω g Y Z).inv ▷ X ≫
      (S.grading.twistAssociator ω (T.obj Y) (T.obj Z) X).hom
  let v := fun Y Z : C => (S.braiding g X hX Y).hom ▷ Z ≫
    (S.grading.twistAssociator ω (T.obj Y) X Z).hom ≫ T.obj Y ◁ (S.braiding g X hX Z).hom
  change u Y Z = v Y Z
  have nA : ∀ {A B D A' B' D' : C} (p : A ⟶ A') (q : B ⟶ B') (r : D ⟶ D'),
      ((p ⊗ₘ q) ⊗ₘ r) ≫ (S.grading.twistAssociator ω A' B' D').hom =
        (S.grading.twistAssociator ω A B D).hom ≫ (p ⊗ₘ (q ⊗ₘ r)) := fun p q r =>
    (S.grading.twistMonoidal ω hω.1).associator_naturality p q r
  have nT : ∀ {A B Y Z : C} (f : A ⟶ Y) (f' : B ⟶ Z),
      T.map (f ⊗ₘ f') ≫ (tensorIso S ω g Y Z).inv =
        (tensorIso S ω g A B).inv ≫ (T.map f ⊗ₘ T.map f') := fun f f' => by
    rw [Iso.comp_inv_eq, Category.assoc, tensorIso_natural, Iso.inv_hom_id_assoc]
  have nat : ∀ {A B Y Z : C} (f : A ⟶ Y) (f' : B ⟶ Z), u A B = v A B →
      ((𝟙 X ⊗ₘ f) ⊗ₘ f') ≫ u Y Z = ((𝟙 X ⊗ₘ f) ⊗ₘ f') ≫ v Y Z := by
    intro A B Y Z f f' e
    have hu : ((𝟙 X ⊗ₘ f) ⊗ₘ f') ≫ u Y Z = u A B ≫ (T.map f ⊗ₘ (T.map f' ⊗ₘ 𝟙 X)) := by
      simp only [u, Category.assoc]
      rw [reassoc_of% nA, id_tensorHom, reassoc_of% S.braiding_naturality_right g X hX (f ⊗ₘ f'),
        ← comp_whiskerRight_assoc, nT, comp_whiskerRight_assoc,
        ← tensorHom_id (T.map f ⊗ₘ T.map f') X, nA]
    have hv : ((𝟙 X ⊗ₘ f) ⊗ₘ f') ≫ v Y Z = v A B ≫ (T.map f ⊗ₘ (T.map f' ⊗ₘ 𝟙 X)) := by
      simp only [v, Category.assoc]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, id_tensorHom,
        S.braiding_naturality_right g X hX f, Category.comp_id]
      conv_lhs => rw [← Category.id_comp f', ← tensorHom_comp_tensorHom, tensorHom_id,
        Category.assoc, ← tensorHom_id ((S.action.F g).map f) X, reassoc_of% nA, ← id_tensorHom,
        tensorHom_comp_tensorHom,
        id_tensorHom, S.braiding_naturality_right g X hX f', Category.comp_id]
      conv_rhs => rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, tensorHom_id]
    rw [hu, hv, e]
  refine map_hom_ext S.grading (tensorLeft X ⋙ tensorRight Z) fun a A f hA => ?_
  change (X ◁ f) ▷ Z ≫ _ = (X ◁ f) ▷ Z ≫ _
  rw [← tensorHom_id, ← id_tensorHom]
  refine nat f (𝟙 Z) ?_
  refine map_hom_ext S.grading (tensorLeft (X ⊗ A)) fun b B f' hB => ?_
  change (X ⊗ A) ◁ f' ≫ _ = (X ⊗ A) ◁ f' ≫ _
  rw [← id_tensorHom, ← id_tensorHom_id]
  refine nat (𝟙 A) f' ?_
  simp only [u, v, T]
  rw [tensorIso_inv_of_mem S g hA hB, Grading.twistAssociator_hom_of_mem S.grading ω hX hA hB,
    Grading.twistAssociator_hom_of_mem S.grading ω (S.map_component g a A hA) hX hB,
    Grading.twistAssociator_hom_of_mem S.grading ω (S.map_component g a A hA)
      (S.map_component g b B hB) hX]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [S.hexagon_forward g X hX A B]
  congr 1
  simp only [← Units.val_mul]
  refine congrArg Units.val (Additive.ofMul.injective ?_)
  simp only [tensorScalar, ofMul_mul, ofMul_inv]
  abel

include hω in
theorem twisted_hexagon_reverse (g h : G) (X Y : C) (hX : S.grading.component g X)
    (hY : S.grading.component h Y) (Z : C) :
    (S.grading.twistAssociator ω X Y Z).inv ≫
        (S.braiding (g * h) (X ⊗ Y) (S.grading.tensor_mem hX hY) Z).hom ≫
        (compositionIso S ω g h).inv.app Z ▷ (X ⊗ Y) ≫
        (S.grading.twistAssociator ω ((S.action.F g).obj ((S.action.F h).obj Z)) X Y).inv =
      X ◁ (S.braiding h Y hY Z).hom ≫
        (S.grading.twistAssociator ω X ((S.action.F h).obj Z) Y).inv ≫
        (S.braiding g X hX ((S.action.F h).obj Z)).hom ▷ Y := by
  refine map_hom_ext S.grading (tensorLeft Y ⋙ tensorLeft X) fun l A f hA => ?_
  change X ◁ Y ◁ f ≫ _ = X ◁ Y ◁ f ≫ _
  have nI : ∀ {A B D A' B' D' : C} (p : A ⟶ A') (q : B ⟶ B') (r : D ⟶ D'),
      (p ⊗ₘ (q ⊗ₘ r)) ≫ (S.grading.twistAssociator ω A' B' D').inv =
        (S.grading.twistAssociator ω A B D).inv ≫ ((p ⊗ₘ q) ⊗ₘ r) := fun p q r => by
    rw [Iso.comp_inv_eq, Category.assoc,
      show ((p ⊗ₘ q) ⊗ₘ r) ≫ (S.grading.twistAssociator ω _ _ _).hom =
        (S.grading.twistAssociator ω _ _ _).hom ≫ (p ⊗ₘ (q ⊗ₘ r)) from
          (S.grading.twistMonoidal ω hω.1).associator_naturality p q r,
      Iso.inv_hom_id_assoc]
  have n₁ : X ◁ Y ◁ f ≫ (S.grading.twistAssociator ω X Y Z).inv =
      (S.grading.twistAssociator ω X Y A).inv ≫ (X ⊗ Y) ◁ f := by
    rw [← id_tensorHom, ← id_tensorHom, nI, id_tensorHom_id, id_tensorHom]
  have n₂ : (S.action.F g).map ((S.action.F h).map f) ▷ (X ⊗ Y) ≫
      (S.grading.twistAssociator ω ((S.action.F g).obj ((S.action.F h).obj Z)) X Y).inv =
      (S.grading.twistAssociator ω ((S.action.F g).obj ((S.action.F h).obj A)) X Y).inv ≫
        ((S.action.F g).map ((S.action.F h).map f) ▷ X) ▷ Y := by
    rw [← tensorHom_id, ← id_tensorHom_id, nI, tensorHom_id, tensorHom_id]
  have n₃ : X ◁ (S.action.F h).map f ▷ Y ≫
      (S.grading.twistAssociator ω X ((S.action.F h).obj Z) Y).inv =
      (S.grading.twistAssociator ω X ((S.action.F h).obj A) Y).inv ≫
        (X ◁ (S.action.F h).map f) ▷ Y := by
    rw [← id_tensorHom, ← tensorHom_id, nI, id_tensorHom, tensorHom_id]
  have n₄ : (S.action.F (g * h)).map f ≫ (compositionIso S ω g h).inv.app Z =
      (compositionIso S ω g h).inv.app A ≫ (S.action.F g).map ((S.action.F h).map f) :=
    (compositionIso S ω g h).inv.naturality f
  rw [reassoc_of% n₁, reassoc_of% S.braiding_naturality_right (g * h) (X ⊗ Y) _ f,
    ← comp_whiskerRight_assoc, n₄, comp_whiskerRight_assoc, n₂,
    ← MonoidalCategory.whiskerLeft_comp_assoc, S.braiding_naturality_right h Y hY f,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% n₃, ← comp_whiskerRight,
    S.braiding_naturality_right g X hX ((S.action.F h).map f), comp_whiskerRight]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  have inv_of : ∀ {a b c : G} {A B D : C}, S.grading.component a A → S.grading.component b B →
      S.grading.component c D → (S.grading.twistAssociator ω A B D).inv =
        (((ω a b c)⁻¹ : kˣ) : k) • (α_ A B D).inv := fun {a b c A B D} ha hb hd => by
    rw [← cancel_epi (S.grading.twistAssociator ω A B D).hom, Iso.hom_inv_id,
      Grading.twistAssociator_hom_of_mem S.grading ω ha hb hd]
    simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [inv_of hX hY hA, inv_of (S.map_component g _ _ (S.map_component h l A hA)) hX hY,
    inv_of hX (S.map_component h l A hA) hY, compositionIso_inv_of_mem S g h hA]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [S.hexagon_reverse g h X Y hX hY A]
  congr 1
  simp only [compScalar, ← Units.val_mul]
  refine congrArg Units.val (Additive.ofMul.injective ?_)
  simp only [ofMul_mul, ofMul_inv]
  abel

theorem twisted_braiding_action (g h : G) (X : C) (hX : S.grading.component h X) (Y : C) :
    (S.action.F g).map (S.braiding h X hX Y).hom ≫
        (tensorIso S ω g ((S.action.F h).obj Y) X).inv ≫
        (compositionIso S ω g h).hom.app Y ▷ (S.action.F g).obj X =
      (tensorIso S ω g X Y).inv ≫
        (S.braiding (g * h * g⁻¹) ((S.action.F g).obj X) (S.map_component g h X hX)
          ((S.action.F g).obj Y)).hom ≫
        ((compositionIso S ω (g * h * g⁻¹) g).hom.app Y ≫
          eqToHom (congrArg (fun m => (S.action.F m).obj Y) (inv_mul_cancel_right (g * h) g))) ▷
            (S.action.F g).obj X := by
  refine map_hom_ext S.grading (tensorLeft X ⋙ S.action.F g) fun l A f hA => ?_
  change (S.action.F g).map (X ◁ f) ≫ _ = (S.action.F g).map (X ◁ f) ≫ _
  have nT : ∀ {A B Y Z : C} (p : A ⟶ Y) (q : B ⟶ Z),
      (S.action.F g).map (p ⊗ₘ q) ≫ (tensorIso S ω g Y Z).inv =
        (tensorIso S ω g A B).inv ≫ ((S.action.F g).map p ⊗ₘ (S.action.F g).map q) :=
    fun p q => by rw [Iso.comp_inv_eq, Category.assoc, tensorIso_natural, Iso.inv_hom_id_assoc]
  have n₁ : (S.action.F g).map ((S.action.F h).map f ▷ X) ≫
      (tensorIso S ω g ((S.action.F h).obj Y) X).inv =
      (tensorIso S ω g ((S.action.F h).obj A) X).inv ≫
        (S.action.F g).map ((S.action.F h).map f) ▷ (S.action.F g).obj X := by
    rw [← tensorHom_id, nT, CategoryTheory.Functor.map_id, tensorHom_id]
  have n₂ : (S.action.F g).map (X ◁ f) ≫ (tensorIso S ω g X Y).inv =
      (tensorIso S ω g X A).inv ≫ (S.action.F g).obj X ◁ (S.action.F g).map f := by
    rw [← id_tensorHom, nT, CategoryTheory.Functor.map_id, id_tensorHom]
  have n₃ := (compositionIso S ω g h).hom.naturality f
  have n₄ := (compositionIso S ω (g * h * g⁻¹) g).hom.naturality f
  have n₅ : ∀ {m m' : G} (e : m = m'), (S.action.F m).map f ≫
      eqToHom (congrArg (fun n => (S.action.F n).obj Y) e) =
      eqToHom (congrArg (fun n => (S.action.F n).obj A) e) ≫ (S.action.F m').map f := by
    rintro m _ rfl
    simp
  simp only [Functor.comp_map] at n₃ n₄
  rw [← Functor.map_comp_assoc, S.braiding_naturality_right h X hX f, Functor.map_comp_assoc,
    reassoc_of% n₁, ← comp_whiskerRight, n₃, comp_whiskerRight, reassoc_of% n₂,
    reassoc_of% S.braiding_naturality_right _ _ (S.map_component g h X hX)
      ((S.action.F g).map f),
    ← comp_whiskerRight ((S.action.F (g * h * g⁻¹)).map ((S.action.F g).map f)),
    reassoc_of% n₄, n₅ (inv_mul_cancel_right (g * h) g),
    ← Category.assoc ((compositionIso S ω (g * h * g⁻¹) g).hom.app A), comp_whiskerRight]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [tensorIso_inv_of_mem S g (S.map_component h l A hA) hX, tensorIso_inv_of_mem S g hX hA,
    compositionIso_hom_of_mem S g h hA, compositionIso_hom_of_mem S (g * h * g⁻¹) g hA]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [S.braiding_action g h X hX A]
  congr 1
  simp only [← Units.val_mul, ← mul_inv_rev]
  rw [scalar_action]

/-- The grading of the twisted category: that of the given one. -/
abbrev twistGrading : Grading G (Twisted S hω) where
  component := S.grading.component
  tensor_mem := S.grading.tensor_mem
  eq_zero_of_ne := S.grading.eq_zero_of_ne
  unit_mem := S.grading.unit_mem
  exists_decomposition := S.grading.exists_decomposition
  biproduct_mem := S.grading.biproduct_mem
  isClosedUnderIsomorphisms := S.grading.isClosedUnderIsomorphisms
  isClosedUnderKernels := S.grading.isClosedUnderKernels
  isClosedUnderCokernels := S.grading.isClosedUnderCokernels
  monoidalPreadditive := Grading.Twist.monoidalPreadditiveB S.grading ω hω.1

/-- The **twist of a braided crossed category** by a normalised cocycle. -/
def twistCrossed : BraidedGCrossed k G (Twisted S hω) where
  grading := twistGrading S hω
  action := twistAction S hω
  braiding g X hX Y := S.braiding g X hX Y
  map_add := S.map_add
  map_smul := S.map_smul
  map_component := S.map_component
  braiding_naturality_left := S.braiding_naturality_left
  braiding_naturality_right := S.braiding_naturality_right
  hexagon_forward g X hX Y Z := twisted_hexagon_forward S hω g X hX Y Z
  hexagon_reverse g h X Y hX hY Z := twisted_hexagon_reverse S hω g h X Y hX hY Z
  braiding_action g h X hX Y := twisted_braiding_action S g h X hX Y

/-- The twist of a fusion category is fusion. -/
theorem isFusion_twisted [h : IsFusion k C] : IsFusion k (Twisted S hω) :=
  { toIsMultitensor := Grading.Twist.isMultitensor S.grading ω hω.1
    toIsSemisimple := h.toIsSemisimple
    enoughProjectives := h.enoughProjectives
    finite_simples := h.finite_simples
    unit_end := h.unit_end }

end FurtherTheory.CrossedTwist

end
