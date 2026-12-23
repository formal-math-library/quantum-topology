/-
The square root of the ribbon element in a path monodromy is that of the source.
-/
import Canon.FurtherTheory.AGS.CurveMonodromy
import Canon.Lemmas.FurtherTheory.AGS.GraphStarExists

/-!
# The root of the ribbon element

Alekseev and Schomerus take a root `κ` of the ribbon element that is unitary and for which the
scalar products of the intertwiners are positive.  A root for which there are monodromies has both
properties.

## Main results

* `FurtherTheory.AGS.existsUnique_isPathMonodromy`: every element has exactly one monodromy.
* `FurtherTheory.AGS.IsPathMonodromy.dagger_root`: the root is unitary.
* `FurtherTheory.AGS.IsPathMonodromy.exists_adjoint`: the root has the positivity of the source.
-/

open CategoryTheory MonoidalCategory BraidedCategory TensorCat DaggerCategory
open _root_.AGS

namespace FurtherTheory.AGS

section Exists

variable {n : ℕ} {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {κ : 𝟭 C ≅ 𝟭 C}

/-- **Every element has exactly one monodromy**, for a root of a ribbon structure. -/
theorem existsUnique_isPathMonodromy (h : IsRibbon (κ ≪≫ κ).symm) (P : GluingPattern n)
    (F : CoendAlgebra C) (w : FreeGroup (Fin n)) : ∃! M, IsPathMonodromy κ P F w M :=
  ⟨_, ⟨h, rfl⟩, fun _ hM => hM.2⟩

end Exists

variable {n : ℕ} {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {κ : 𝟭 C ≅ 𝟭 C} {P : GluingPattern n}
  {F : CoendAlgebra C} {w : FreeGroup (Fin n)} {M : Monodromy (GluingPattern.algebra P F).X}

/-- **The root is unitary**, as in the source, if the category is modular. -/
theorem IsPathMonodromy.dagger_root (hM : IsPathMonodromy κ P F w M)
    [Fintype (TensorCat.SimpleClass C)] (h : (sMatrix ℂ (κ ≪≫ κ).symm).Nondegenerate) (V : C) :
    dagger (κ.hom.app V) = κ.inv.app V :=
  FurtherTheory.AGS.dagger_root ⟨⟨inferInstance, hM.1⟩, inferInstance, by convert h⟩ V

/-- **The root has the positivity of the source** for an adjoint of its kind.  As the `*`-operation
of the source reverses tensor products, the adjoint of a map `X ⊗ Y ⟶ Z` is a map `Z ⟶ Y ⊗ X`.
There are such adjoints, natural in the three objects, for which the adjoint of `c'`, the braiding
and `c` compose to `κ_X κ_Y / κ_Z` times the scalar product of `c` and `c'`. -/
theorem IsPathMonodromy.exists_adjoint [IsUnitaryBraidedFusion C] (hM : IsPathMonodromy κ P F w M) :
    ∃ adj : ∀ {X Y Z : C}, (X ⊗ Y ⟶ Z) → (Z ⟶ Y ⊗ X),
      (∀ {X Y Z X' Y' Z' : C} (f : X' ⟶ X) (g : Y' ⟶ Y) (c : X ⊗ Y ⟶ Z) (h : Z ⟶ Z'),
        adj ((f ⊗ₘ g) ≫ c ≫ h) = dagger h ≫ adj c ≫ (dagger g ⊗ₘ dagger f)) ∧
      ∀ {X Y Z : C} {a b k : ℂ}, κ.hom.app X = a • 𝟙 X → κ.hom.app Y = b • 𝟙 Y →
        κ.hom.app Z = k • 𝟙 Z → ∀ c c' : X ⊗ Y ⟶ Z,
          adj c' ≫ (β_ Y X).hom ≫ c = (a * b / k) • (dagger c' ≫ c) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  let S : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X := fun X Y =>
    κ.hom.app (X ⊗ Y) ≫ (κ.inv.app X ⊗ₘ κ.inv.app Y) ≫ (β_ X Y).hom
  have hS {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
      (f ⊗ₘ g) ≫ S X' Y' = S X Y ≫ (g ⊗ₘ f) := by
    have h1 : (f ⊗ₘ g) ≫ κ.hom.app (X' ⊗ Y') = κ.hom.app (X ⊗ Y) ≫ (f ⊗ₘ g) :=
      κ.hom.naturality (f ⊗ₘ g)
    have h2 : f ≫ κ.inv.app X' = κ.inv.app X ≫ f := κ.inv.naturality f
    have h3 : g ≫ κ.inv.app Y' = κ.inv.app Y ≫ g := κ.inv.naturality g
    simp only [S]
    rw [reassoc_of% h1, Category.assoc, Category.assoc, ← braiding_naturality,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h2, h3]
  refine ⟨fun {X Y _} c => dagger c ≫ S X Y, fun f g c h => ?_,
    fun {X Y Z a b k} ha hb hk c c' => ?_⟩
  · show dagger ((f ⊗ₘ g) ≫ c ≫ h) ≫ _ = dagger h ≫ (dagger c ≫ _) ≫ _
    rw [dagger_comp, dagger_comp, IsUnitaryFusion.dagger_tensorHom]
    simp only [Category.assoc, hS]
  · have ht : κ.inv.app (X ⊗ Y) ≫ κ.inv.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫
      ((κ.inv.app X ≫ κ.inv.app X) ⊗ₘ (κ.inv.app Y ≫ κ.inv.app Y)) := hM.1.1 X Y
    have hX : κ.inv.app X ≫ κ.hom.app X = 𝟙 X := κ.inv_hom_id_app X
    have hY : κ.inv.app Y ≫ κ.hom.app Y = 𝟙 Y := κ.inv_hom_id_app Y
    have hXY : κ.inv.app (X ⊗ Y) ≫ κ.hom.app (X ⊗ Y) = 𝟙 (X ⊗ Y) := κ.inv_hom_id_app _
    have hXY' : κ.hom.app (X ⊗ Y) ≫ κ.inv.app (X ⊗ Y) = 𝟙 (X ⊗ Y) := κ.hom_inv_id_app _
    have hβ : (β_ X Y).hom ≫ (β_ Y X).hom = κ.inv.app (X ⊗ Y) ≫ κ.inv.app (X ⊗ Y) ≫
        ((κ.hom.app X ≫ κ.hom.app X) ⊗ₘ (κ.hom.app Y ≫ κ.hom.app Y)) := by
      rw [reassoc_of% ht, tensorHom_comp_tensorHom]
      simp [reassoc_of% hX, hX, reassoc_of% hY, hY]
    have hU : (S X Y ≫ (β_ Y X).hom) ≫ κ.hom.app (X ⊗ Y) = κ.hom.app X ⊗ₘ κ.hom.app Y := by
      have h1 : (κ.inv.app X ⊗ₘ κ.inv.app Y) ≫ κ.inv.app (X ⊗ Y) =
        κ.inv.app (X ⊗ Y) ≫ (κ.inv.app X ⊗ₘ κ.inv.app Y) := κ.inv.naturality _
      have h2 : ((κ.hom.app X ≫ κ.hom.app X) ⊗ₘ (κ.hom.app Y ≫ κ.hom.app Y)) ≫ κ.hom.app (X ⊗ Y) =
        κ.hom.app (X ⊗ Y) ≫ ((κ.hom.app X ≫ κ.hom.app X) ⊗ₘ (κ.hom.app Y ≫ κ.hom.app Y)) :=
          κ.hom.naturality _
      simp only [S, Category.assoc]
      rw [reassoc_of% hβ, h2, reassoc_of% h1, reassoc_of% hXY', reassoc_of% hXY,
        tensorHom_comp_tensorHom, reassoc_of% hX, reassoc_of% hY]
    have hc : κ.hom.app (X ⊗ Y) ≫ c = k • c := by
      rw [show κ.hom.app (X ⊗ Y) ≫ c = c ≫ κ.hom.app Z from (κ.hom.naturality c).symm, hk,
        Linear.comp_smul, Category.comp_id]
    have e : k • ((S X Y ≫ (β_ Y X).hom) ≫ c) = (a * b) • c := by
      rw [← Linear.comp_smul, ← hc, ← Category.assoc, hU, ha, hb]
      simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
    have e' : k • ((dagger c' ≫ S X Y) ≫ (β_ Y X).hom ≫ c) = (a * b) • (dagger c' ≫ c) := by
      simpa only [Category.assoc, Linear.comp_smul] using congrArg (dagger c' ≫ ·) e
    by_cases h0 : k = 0
    · have hz : 𝟙 Z = 0 := by
        rw [← show κ.hom.app Z ≫ κ.inv.app Z = 𝟙 Z from κ.hom_inv_id_app Z, hk, h0, zero_smul]
        exact Limits.zero_comp
      rw [← Category.id_comp (dagger c' ≫ c), hz, Limits.zero_comp, smul_zero]
      exact (Category.id_comp _).symm.trans (by rw [hz, Limits.zero_comp])
    · rw [div_eq_inv_mul, mul_smul, ← e', smul_smul, inv_mul_cancel₀ h0, one_smul]

end FurtherTheory.AGS
