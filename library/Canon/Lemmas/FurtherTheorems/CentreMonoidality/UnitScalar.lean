/-
Endomorphisms of the unit object that commute with the values of a monoidal functor.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.TensorSlices
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Connected

/-!
# Endomorphisms of the unit object of a product

Let `T : C × D ⥤ E` be a monoidal functor whose values have tensors of morphisms as morphisms, and
let the central endomorphisms of the unit objects of `C` and of `D` be scalars.

* `FurtherTheorems.CentreMonoidality.exists_eq_smul_of_commute`: an endomorphism of the unit object of
  `E` that acts in the same way from both sides on all values of `T` is a scalar.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct TensorCat Module
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u₁ u₂ u₃

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k]

section Linear

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The left action of endomorphisms of the unit object on an object, as a linear map. -/
def unitLeftLinear (x : C) : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] (x ⟶ x) where
  toFun r := unitLeftMul r x
  map_add' r s := by simp [unitLeftMul]
  map_smul' a r := by simp [unitLeftMul, MonoidalLinear.smul_whiskerRight]

/-- The right action of endomorphisms of the unit object on an object, as a linear map. -/
def unitRightLinear (x : C) : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] (x ⟶ x) where
  toFun r := unitRightMul r x
  map_add' r s := by simp [unitRightMul]
  map_smul' a r := by simp [unitRightMul, MonoidalLinear.whiskerLeft_smul]

end Linear

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] {T : C × D ⥤ E} [T.Monoidal]
  (hom : ∀ (X X' : C) (Y Y' : D),
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))

include hom in
/-- An endomorphism of the unit object of the target that acts in the same way from both sides on
all values of the functor is a scalar. -/
theorem exists_eq_smul_of_commute [Module.Finite k (𝟙_ C ⟶ 𝟙_ C)] [Module.Finite k (𝟙_ D ⟶ 𝟙_ D)]
    (hC0 : 𝟙 (𝟙_ C) ≠ 0)
    (hC : ∀ r : 𝟙_ C ⟶ 𝟙_ C, IsCentralUnitEnd r → ∃ a : k, r = a • 𝟙 _)
    (hD : ∀ r : 𝟙_ D ⟶ 𝟙_ D, IsCentralUnitEnd r → ∃ a : k, r = a • 𝟙 _) (r : 𝟙_ E ⟶ 𝟙_ E)
    (h : ∀ x y, unitLeftMul r (T.obj (x, y)) = unitRightMul r (T.obj (x, y))) :
    ∃ a : k, r = a • 𝟙 _ := by
  obtain ⟨e, he⟩ := hom (𝟙_ C) (𝟙_ C) (𝟙_ D) (𝟙_ D)
  -- the endomorphism as a tensor
  let Φ : (𝟙_ C ⟶ 𝟙_ C) ⊗[k] (𝟙_ D ⟶ 𝟙_ D) →ₗ[k] (𝟙_ E ⟶ 𝟙_ E) :=
    Linear.leftComp k _ (ε T) ∘ₗ Linear.rightComp k _ (η T) ∘ₗ e.toLinearMap
  have hΦ : ∀ a b, Φ (a ⊗ₜ b) = unitEndMap T (Prod.mkHom a b) := fun a b => by
    change ε T ≫ e (a ⊗ₜ b) ≫ η T = _
    rw [he]
    rfl
  have hΦ₁ : Φ (𝟙 _ ⊗ₜ 𝟙 _) = 𝟙 _ := (hΦ _ _).trans (unitEndMap_id T)
  obtain ⟨t, rfl⟩ : ∃ t, Φ t = r := ⟨e.symm (η T ≫ r ≫ ε T), by
    change ε T ≫ e (e.symm _) ≫ η T = r
    simp⟩
  -- the equations in terms of the tensor
  have key : ∀ x y, TensorProduct.map (unitLeftLinear x) (unitLeftLinear y) t =
      TensorProduct.map (unitRightLinear x) (unitRightLinear y) t := fun x y => by
    obtain ⟨e', he'⟩ := hom x x y y
    apply e'.injective
    have h₁ : e'.toLinearMap ∘ₗ TensorProduct.map (unitLeftLinear x) (unitLeftLinear y) =
        unitLeftLinear (T.obj (x, y)) ∘ₗ Φ := TensorProduct.ext' fun a b => by
      refine (he' _ _).trans (Eq.trans ?_ (congrArg (unitLeftLinear (k := k) _) (hΦ a b).symm))
      exact (unitLeftMul_unitEndMap T (Prod.mkHom a b) (x, y)).symm
    have h₂ : e'.toLinearMap ∘ₗ TensorProduct.map (unitRightLinear x) (unitRightLinear y) =
        unitRightLinear (T.obj (x, y)) ∘ₗ Φ := TensorProduct.ext' fun a b => by
      refine (he' _ _).trans (Eq.trans ?_ (congrArg (unitRightLinear (k := k) _) (hΦ a b).symm))
      exact (unitRightMul_unitEndMap T (Prod.mkHom a b) (x, y)).symm
    exact (LinearMap.congr_fun h₁ t).trans ((h x y).trans (LinearMap.congr_fun h₂ t).symm)
  have hl : unitLeftLinear (k := k) (𝟙_ C) = LinearMap.id := LinearMap.ext unitLeftMul_tensorUnit
  have hr : unitRightLinear (k := k) (𝟙_ C) = LinearMap.id := LinearMap.ext unitRightMul_tensorUnit
  have hl' : unitLeftLinear (k := k) (𝟙_ D) = LinearMap.id := LinearMap.ext unitLeftMul_tensorUnit
  have hr' : unitRightLinear (k := k) (𝟙_ D) = LinearMap.id :=
    LinearMap.ext unitRightMul_tensorUnit
  obtain ⟨s, hs⟩ := exists_forall_map_eq (I := Unit) (J := Unit)
    (p := fun _ => LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C)))
    (q := fun _ => LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ D)))
    (fun a ha => (smul_eq_zero.1 (ha ())).resolve_right hC0) (fun _ _ => t)
    (fun _ f => by
      obtain ⟨a, ha⟩ := hC (sliceLeft f t) fun x => by
        have hx := congrArg (sliceLeft f) (key x (𝟙_ D))
        rw [sliceLeft_map, sliceLeft_map, hl', hr', LinearMap.comp_id] at hx
        exact hx
      exact ⟨a, fun _ => ha.symm⟩)
    (fun _ f => by
      obtain ⟨a, ha⟩ := hD (sliceRight f t) fun x => by
        have hx := congrArg (sliceRight f) (key (𝟙_ C) x)
        rw [sliceRight_map, sliceRight_map, hl, hr, LinearMap.comp_id] at hx
        exact hx
      exact ⟨a, fun _ => ha.symm⟩)
  obtain ⟨a, rfl⟩ := (TensorProduct.lid k k).symm.surjective s
  refine ⟨a, ?_⟩
  rw [← hs () (), TensorProduct.lid_symm_apply, TensorProduct.map_tmul]
  simp only [LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.tmul_smul, map_smul, hΦ₁]

end FurtherTheorems.CentreMonoidality
