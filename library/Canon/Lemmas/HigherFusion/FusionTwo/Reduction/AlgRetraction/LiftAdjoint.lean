/-
Adjunctions of module transformations lifted along forgetting.
-/
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.LiftComp
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModuleAdjunction

/-!
# Adjunctions of module transformations

An adjunction between module transformations of composites with forgetting, with compatible
components, lifts to module transformations of augmented objects.

* `HigherFusion.Reduction.liftForgetAdjunction`: the lifted adjunction.
-/

universe w v u w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

/-- The first triangle with identities inserted. -/
theorem core_triangle_left {B : Type*} [Bicategory B] {p q : B} {x : p ⟶ q} {y : q ⟶ p}
    (adj : Bicategory.Adjunction x y) :
    𝟙 (𝟙 p) ▷ x ≫ adj.unit ▷ x ≫ 𝟙 (x ≫ y) ▷ x ≫ (α_ x y x).hom ≫ x ◁ 𝟙 (y ≫ x) ≫
      x ◁ adj.counit ≫ x ◁ 𝟙 (𝟙 q) = (λ_ x).hom ≫ (ρ_ x).inv := by
  simpa [leftZigzag, bicategoricalComp] using adj.left_triangle

/-- The second triangle with identities inserted. -/
theorem core_triangle_right {B : Type*} [Bicategory B] {p q : B} {x : p ⟶ q} {y : q ⟶ p}
    (adj : Bicategory.Adjunction x y) :
    y ◁ 𝟙 (𝟙 p) ≫ y ◁ adj.unit ≫ y ◁ 𝟙 (x ≫ y) ≫ (α_ y x y).inv ≫ 𝟙 (y ≫ x) ▷ y ≫
      adj.counit ▷ y ≫ 𝟙 (𝟙 q) ▷ y = (ρ_ y).hom ≫ (λ_ y).inv := by
  simpa [rightZigzag, bicategoricalComp] using adj.right_triangle

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] {A : ModuleTwoCategory MC N}

variable {e : M} {a : e ⟶ e} {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a}
  {F G : ModuleTwoFunctor A (algModule MC μ η)}
  {θ : F.comp (forgetModule MC μ η) ⟶ G.comp (forgetModule MC μ η)}
  {φ : G.comp (forgetModule MC μ η) ⟶ F.comp (forgetModule MC μ η)}
  (hθ : ∀ m : N, (endMonad MC.toTensorAssociator μ η).Mem (F.obj m) (G.obj m) (θ.trans.app m))
  (hφ : ∀ m : N, (endMonad MC.toTensorAssociator μ η).Mem (G.obj m) (F.obj m) (φ.trans.app m))

/-- An adjunction with compatible components lifts. -/
def liftForgetAdjunction (adj : Bicategory.Adjunction θ φ) :
    Bicategory.Adjunction (liftForget θ hθ) (liftForget φ hφ) where
  unit := (liftForgetId fun m => TransMonad.mem_id (F.obj m)).inv ≫
    liftForgetModification _ (hθ' := fun m => TransMonad.mem_comp (hθ m) (hφ m)) adj.unit ≫
    (liftForgetComp hθ hφ fun m => TransMonad.mem_comp (hθ m) (hφ m)).inv
  counit := (liftForgetComp hφ hθ fun m => TransMonad.mem_comp (hφ m) (hθ m)).hom ≫
    liftForgetModification _ (hθ' := fun m => TransMonad.mem_id (G.obj m)) adj.counit ≫
    (liftForgetId fun m => TransMonad.mem_id (G.obj m)).hom
  left_triangle := modification_ext fun m => by
    unfold leftZigzag
    simp [bicategoricalComp]
    exact core_triangle_left (appAdjunction adj m)
  right_triangle := modification_ext fun m => by
    unfold rightZigzag
    simp [bicategoricalComp]
    exact core_triangle_right (appAdjunction adj m)

end HigherFusion.Reduction
