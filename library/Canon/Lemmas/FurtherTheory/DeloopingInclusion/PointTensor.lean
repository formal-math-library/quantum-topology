import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Inclusion
import Canon.Lemmas.FurtherTheory.DeloopingInclusion.ModuleCategories

/-!
# Tensoring over the trivial algebra

Let `x` be an object of a multifusion category, as a bimodule over the trivial algebra. The
projection `x ⊗ a ⟶ x ⊗_1 a` is invertible and natural, and it respects the action, the identity
bimodule and the composition of bimodules. So tensoring over the trivial algebra with `x` is
`a ↦ x ⊗ a`, coherently.

## Main results

* `FurtherTheory.DeloopingInclusion.pointProjection`: the projection as an isomorphism of modules.
* `FurtherTheory.DeloopingInclusion.pointProjection_act`: it respects the action.
* `FurtherTheory.DeloopingInclusion.pointProjection_id`,
  `FurtherTheory.DeloopingInclusion.pointProjection_comp`: coherence.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite Bicategory HigherFusion
open scoped MonObj MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FurtherTheory.DeloopingInclusion

open SeparableMonad CategoryTheory.SemisimpleModuleCat Functor.LaxRightLinear

variable (k : Type w) [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [TensorCat.IsMultifusion k A] [IsIdempotentComplete A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An object as a bimodule over the trivial algebra. -/
abbrev pointBimod (x : A) : pointMonad A ⟶ pointMonad A :=
  MonadBimod.ofHom (a := MonoidalDelooping.star A) (b := MonoidalDelooping.star A) (mop x)

/-- The projection `x ⊗ a ⟶ x ⊗_1 a`. -/
abbrev pointπ (x a : A) := (tensorData (pointBimod x)).π (pointModule a)

instance isIso_pointπ (x a : A) : IsIso (pointπ x a) :=
  isIso_colimit_cocone_parallelPair_of_eq
    (c := Cofork.ofπ _ ((tensorData (pointBimod x)).balanced (pointModule a))) (by
    change (ρ_ x).hom ▷ a = (α_ x (𝟙_ A) a).hom ≫ x ◁ (λ_ a).hom
    simp) ((tensorData (pointBimod x)).isColimit (pointModule a))

/-- The projection as an isomorphism of modules over the trivial algebra. -/
def pointProjection (x a : A) : pointModule (x ⊗ a) ≅
    (Bimod.leftModTensor (bimod (pointBimod x))).obj (pointModule a) :=
  pointModIso (@asIso _ _ _ _ _ (isIso_pointπ x a))

omit [Preadditive A] [MonoidalPreadditive A] in
/-- The projection is natural. -/
theorem pointProjection_natural (x : A) {a b : A} (f : a ⟶ b) :
    x ◁ f ≫ pointπ x b = pointπ x a ≫ ((Bimod.leftModTensor (bimod (pointBimod x))).map
      (pointModHom (X := pointModule a) (Y := pointModule b) f)).hom :=
  (tensorData (pointBimod x)).naturality (pointModHom (X := pointModule a) (Y := pointModule b) f)

omit [Preadditive A] [MonoidalPreadditive A] in
/-- The projection respects the action. -/
theorem pointProjection_act (x m c : A) :
    pointπ x (m ⊗ c) ≫ ((Bimod.leftModTensor (bimod (pointBimod x))).map
        (pointModIso (X := pointModule (m ⊗ c)) (Y := pointModule m ⊙ᵣ c)
          (Iso.refl (m ⊗ c))).hom).hom ≫
        (Functor.OplaxRightLinear.δᵣ (Bimod.leftModTensor (bimod (pointBimod x)))
          (pointModule m) c).hom =
      (α_ x m c).inv ≫ pointπ x m ▷ c := by
  let T := Bimod.leftModTensor (bimod (pointBimod x))
  have h₁ := (tensorData (pointBimod x)).π_μᵣ (pointModule m) c
  have h₂ := (tensorData (pointBimod x)).naturality
    (pointModIso (X := pointModule (m ⊗ c)) (Y := pointModule m ⊙ᵣ c) (Iso.refl (m ⊗ c))).hom
  have h₃ : (μᵣ T (pointModule m) c).hom ≫
      (Functor.OplaxRightLinear.δᵣ T (pointModule m) c).hom = 𝟙 _ :=
    congrArg Mod.Hom.hom (Functor.RightLinear.μᵣ_comp_δᵣ T (pointModule m) c)
  rw [← reassoc_of% h₂, ← h₁]
  change x ◁ 𝟙 (m ⊗ c) ≫ ((α_ x m c).inv ≫ _ ≫ _) ≫ _ = _
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
  rw [h₃]
  erw [Category.comp_id]

/-- A map of bimodules acts on the first factor. -/
theorem pointProjection_map₂ {x y : A} (φ : pointBimod x ⟶ pointBimod y) (m : A) :
    (bimodHom φ).hom ▷ m ≫ pointπ y m =
      pointπ x m ≫ ((leftModMap₂ k φ).1.app (pointModule m)).hom := by
  rw [π_leftModMap₂]

/-- At the identity bimodule the projection is the unitor. -/
theorem pointProjection_id (φ : pointBimod (𝟙_ A) ⟶ 𝟙 (pointMonad A))
    (hφ : (bimodHom φ).hom = 𝟙 (𝟙_ A)) (m : A) :
    pointπ (𝟙_ A) m ≫ ((leftModMap₂ k φ).1.app (pointModule m)).hom ≫
      ((leftModMapId k (pointMonad A)).hom.1.app (pointModule m)).hom = (λ_ m).hom := by
  rw [reassoc_of% π_leftModMap₂, hφ, π_leftModMapId]
  change 𝟙 (𝟙_ A) ▷ m ≫ (λ_ m).hom = _
  simp

/-- At a composite the projection is made of the two projections. -/
theorem pointProjection_comp (x y : A) (φ : pointBimod (y ⊗ x) ⟶ pointBimod x ≫ pointBimod y)
    (hφ : (bimodHom φ).hom = bimodCompπ (pointBimod x) (pointBimod y)) (m : A) :
    pointπ (y ⊗ x) m ≫ ((leftModMap₂ k φ).1.app (pointModule m)).hom ≫
        ((leftModMapComp k (pointBimod x) (pointBimod y)).hom.1.app (pointModule m)).hom =
      (α_ y x m).hom ≫ pointπ y (x ⊗ m) ≫
        ((Bimod.leftModTensor (bimod (pointBimod y))).map (pointProjection x m).hom).hom := by
  rw [reassoc_of% π_leftModMap₂, hφ, ← (tensorData (pointBimod y)).naturality]
  exact π_leftModMapComp k (pointBimod x) (pointBimod y) (pointModule m)

end FurtherTheory.DeloopingInclusion

end
