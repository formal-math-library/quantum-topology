import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Extending symmetric monoidal functors

Let `F : C ⥤ C'` be a symmetric monoidal functor that is essentially surjective.  A symmetric
monoidal functor `Z` on `C` extends over `C'` when all morphisms of `C'` between objects of the
image have values, compatible with composition and products.

* `FurtherTheory.exists_iso_of_natural`: the extension is unique.
* `FurtherTheory.Values F Z`: the values.
* `FurtherTheory.Values.functor A`: the extension.
* `FurtherTheory.Values.compIso A`: it restricts to `Z`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace FurtherTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C']
  {V : Type u₃} [Category.{v₃} V] [MonoidalCategory V]

/-- A monoidal isomorphism of functors on the image of `F` that is natural for all morphisms there
extends. -/
theorem exists_iso_of_natural {F : C ⥤ C'} [F.Monoidal] [F.EssSurj] {Z Z' : C' ⥤ V} [Z.LaxMonoidal]
    [Z'.LaxMonoidal] (e : F ⋙ Z ≅ F ⋙ Z') [NatTrans.IsMonoidal e.hom]
    (he : ∀ {M N : C} (φ : F.obj M ⟶ F.obj N), Z.map φ ≫ e.hom.app N = e.hom.app M ≫ Z'.map φ) :
    ∃ i : Z ≅ Z', NatTrans.IsMonoidal i.hom ∧ ∀ M, i.hom.app (F.obj M) = e.hom.app M := by
  let c (X : C') : Z.obj X ≅ Z'.obj X := Z.mapIso (F.objObjPreimageIso X).symm ≪≫
    e.app (F.objPreimage X) ≪≫ Z'.mapIso (F.objObjPreimageIso X)
  have hc (X : C') : (c X).hom = Z.map (F.objObjPreimageIso X).inv ≫
    e.hom.app (F.objPreimage X) ≫ Z'.map (F.objObjPreimageIso X).hom := rfl
  have key {X : C'} {M : C} (φ : X ⟶ F.obj M) : Z.map φ ≫ e.hom.app M = (c X).hom ≫ Z'.map φ := by
    rw [← cancel_epi (Z.map (F.objObjPreimageIso X).hom), ← Z.map_comp_assoc, he, Z'.map_comp, hc]
    simp
  have hF (M : C) : (c (F.obj M)).hom = e.hom.app M := by
    simpa using (key (𝟙 (F.obj M))).symm
  have hn {X Y : C'} (φ : X ⟶ Y) : Z.map φ ≫ (c Y).hom = (c X).hom ≫ Z'.map φ := by
    rw [hc Y, ← Z.map_comp_assoc, ← Category.assoc, key, Category.assoc, ← Z'.map_comp]
    simp
  refine ⟨NatIso.ofComponents c hn, ⟨?_, fun X Y => ?_⟩, hF⟩
  · change ε Z ≫ (c _).hom = ε Z'
    have h := NatTrans.IsMonoidal.unit (τ := e.hom)
    rw [comp_ε, comp_ε, Category.assoc, key] at h
    simpa using h =≫ Z'.map (η F)
  · change μ Z X Y ≫ (c _).hom = ((c X).hom ⊗ₘ (c Y).hom) ≫ μ Z' X Y
    have h := NatTrans.IsMonoidal.tensor (τ := e.hom) (F.objPreimage X) (F.objPreimage Y)
    rw [comp_μ, comp_μ, Category.assoc, key] at h
    have h' : μ Z _ _ ≫ (c _).hom =
        (e.hom.app (F.objPreimage X) ⊗ₘ e.hom.app (F.objPreimage Y)) ≫ μ Z' _ _ := by
      simpa using h =≫ Z'.map (δ F _ _)
    rw [hc X, hc Y, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc,
      Category.assoc, μ_natural, ← reassoc_of% h', ← hn, μ_natural_assoc, ← Z.map_comp_assoc]
    simp

/-- Values of the morphisms between objects in the image of `F` that extend those of `Z`. -/
structure Values (F : C ⥤ C') (Z : C ⥤ V) [F.Monoidal] [Z.Monoidal] where
  /-- The value of a morphism. -/
  val {M N : C} : (F.obj M ⟶ F.obj N) → (Z.obj M ⟶ Z.obj N)
  val_map {M N : C} (g : M ⟶ N) : val (F.map g) = Z.map g
  val_comp {M N K : C} (φ : F.obj M ⟶ F.obj N) (φ' : F.obj N ⟶ F.obj K) :
    val (φ ≫ φ') = val φ ≫ val φ'
  val_whiskerLeft (X : C) {M N : C} (φ : F.obj M ⟶ F.obj N) :
    val (δ F X M ≫ F.obj X ◁ φ ≫ μ F X N) = δ Z X M ≫ Z.obj X ◁ val φ ≫ μ Z X N

namespace Values

variable [BraidedCategory C] [BraidedCategory C'] [BraidedCategory V] {F : C ⥤ C'} {Z : C ⥤ V}
  [F.Braided] [Z.Braided] (A : Values F Z)

attribute [reassoc] val_comp

theorem val_id (M : C) : A.val (𝟙 (F.obj M)) = 𝟙 _ := by
  rw [← F.map_id, A.val_map, Z.map_id]

@[reassoc]
theorem whiskerLeft_val (X : C) {M N : C} (φ : F.obj M ⟶ F.obj N) :
    Z.obj X ◁ A.val φ ≫ μ Z X N = μ Z X M ≫ A.val (δ F X M ≫ F.obj X ◁ φ ≫ μ F X N) := by
  simp [A.val_whiskerLeft]

@[reassoc]
theorem val_whiskerRight {M N : C} (φ : F.obj M ⟶ F.obj N) (X : C) :
    A.val φ ▷ Z.obj X ≫ μ Z N X = μ Z M X ≫ A.val (δ F M X ≫ φ ▷ F.obj X ≫ μ F N X) := by
  have h : δ F M X ≫ (β_ _ _).hom = F.map (β_ M X).hom ≫ δ F X M := by
    rw [Functor.map_braiding]
    simp
  rw [← cancel_mono (Z.map (β_ N X).hom), Category.assoc, Category.assoc, ← A.val_map, ← A.val_comp]
  simp only [Category.assoc, Functor.LaxBraided.braided, reassoc_of% h, A.val_map, A.val_comp,
    BraidedCategory.braiding_naturality_left_assoc, A.whiskerLeft_val,
    Functor.LaxBraided.braided_assoc]

/-- Isomorphic objects have isomorphic values. -/
@[simps]
def mapIso {M N : C} (e : F.obj M ≅ F.obj N) : Z.obj M ≅ Z.obj N where
  hom := A.val e.hom
  inv := A.val e.inv
  hom_inv_id := by rw [← A.val_comp, e.hom_inv_id, A.val_id]
  inv_hom_id := by rw [← A.val_comp, e.inv_hom_id, A.val_id]

variable [F.EssSurj]

/-- The extension of `Z`. -/
def functor : C' ⥤ V where
  obj X := Z.obj (F.objPreimage X)
  map φ := A.val ((F.objObjPreimageIso _).hom ≫ φ ≫ (F.objObjPreimageIso _).inv)
  map_id X := by simp [A.val_id]
  map_comp φ φ' := by simp [← A.val_comp]

variable (F) in
/-- The preimage of a product. -/
def preimageTensorIso (X Y : C') :
    F.obj (F.objPreimage X ⊗ F.objPreimage Y) ≅ F.obj (F.objPreimage (X ⊗ Y)) :=
  (Functor.Monoidal.μIso F _ _).symm ≪≫ (F.objObjPreimageIso X ⊗ᵢ F.objObjPreimageIso Y) ≪≫
    (F.objObjPreimageIso (X ⊗ Y)).symm

/-- The extension is monoidal. -/
def coreMonoidal : A.functor.CoreMonoidal where
  εIso := Functor.Monoidal.εIso Z ≪≫
    A.mapIso ((Functor.Monoidal.εIso F).symm ≪≫ (F.objObjPreimageIso (𝟙_ C')).symm)
  μIso X Y := Functor.Monoidal.μIso Z _ _ ≪≫ A.mapIso (preimageTensorIso F X Y)
  μIso_hom_natural_left f X' := by
    simp [functor, preimageTensorIso, A.val_whiskerRight_assoc, ← A.val_comp, tensorHom_def,
      whisker_exchange_assoc]
  μIso_hom_natural_right X' f := by
    simp [functor, preimageTensorIso, A.whiskerLeft_val_assoc, ← A.val_comp, tensorHom_def,
      whisker_exchange_assoc]
  associativity X Y W := by
    simp only [functor, preimageTensorIso, Iso.trans_hom, mapIso_hom, comp_whiskerRight,
      whiskerLeft_comp, Category.assoc, Functor.Monoidal.μIso_hom, A.whiskerLeft_val_assoc,
      A.val_whiskerRight_assoc, ← A.val_comp]
    rw [← Functor.LaxMonoidal.associativity_assoc, ← A.val_map, ← A.val_comp]
    congr 3
    simp only [tensorIso_hom, tensorHom_def, Iso.symm_hom, Functor.Monoidal.μIso_inv,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      inv_hom_whiskerRight_assoc]
    simp [whisker_exchange_assoc, -whiskerRight_tensor, associator_naturality_left_assoc]
  left_unitality X := by
    simp [functor, preimageTensorIso, A.val_whiskerRight_assoc, ← A.val_comp, tensorHom_def,
      A.val_map]
  right_unitality X := by
    simp [functor, preimageTensorIso, A.whiskerLeft_val_assoc, ← A.val_comp, tensorHom_def,
      whisker_exchange_assoc, A.val_map]

/-- The extension is symmetric. -/
instance : A.functor.Braided where
  toMonoidal := A.coreMonoidal.toMonoidal
  braided X Y := by
    change (μ Z (F.objPreimage X) (F.objPreimage Y) ≫ A.val (preimageTensorIso F X Y).hom) ≫
        A.val ((F.objObjPreimageIso (X ⊗ Y)).hom ≫ (β_ X Y).hom ≫
          (F.objObjPreimageIso (Y ⊗ X)).inv) =
      (β_ (Z.obj (F.objPreimage X)) (Z.obj (F.objPreimage Y))).hom ≫
        μ Z (F.objPreimage Y) (F.objPreimage X) ≫ A.val (preimageTensorIso F Y X).hom
    rw [← Functor.LaxBraided.braided_assoc, ← A.val_map, Category.assoc, ← A.val_comp, ← A.val_comp]
    simp [preimageTensorIso]

/-- The extension restricts to `Z`. -/
def compIso : F ⋙ A.functor ≅ Z :=
  NatIso.ofComponents (fun M => A.mapIso (F.objObjPreimageIso (F.obj M))) fun g => by
    simp [functor, ← A.val_map, ← A.val_comp]

/-- The extension has the given values. -/
theorem functor_map_comp_compIso {M N : C} (φ : F.obj M ⟶ F.obj N) :
    A.functor.map φ ≫ A.compIso.hom.app N = A.compIso.hom.app M ≫ A.val φ := by
  change A.val ((F.objObjPreimageIso (F.obj M)).hom ≫ φ ≫ (F.objObjPreimageIso (F.obj N)).inv) ≫
    A.val (F.objObjPreimageIso (F.obj N)).hom = A.val (F.objObjPreimageIso (F.obj M)).hom ≫ A.val φ
  simp [← A.val_comp]

instance : NatTrans.IsMonoidal A.compIso.hom where
  unit := by
    change ((ε Z ≫ A.val (η F ≫ (F.objObjPreimageIso (𝟙_ C')).inv)) ≫
      A.val ((F.objObjPreimageIso (𝟙_ C')).hom ≫ ε F ≫ (F.objObjPreimageIso (F.obj (𝟙_ C))).inv)) ≫
        A.val (F.objObjPreimageIso (F.obj (𝟙_ C))).hom = ε Z
    simp [← A.val_comp, A.val_id]
  tensor M N := by
    change ((μ Z _ _ ≫ A.val (preimageTensorIso F (F.obj M) (F.obj N)).hom) ≫
      A.val ((F.objObjPreimageIso (F.obj M ⊗ F.obj N)).hom ≫ μ F M N ≫
        (F.objObjPreimageIso (F.obj (M ⊗ N))).inv)) ≫
          A.val (F.objObjPreimageIso (F.obj (M ⊗ N))).hom =
      (A.val (F.objObjPreimageIso (F.obj M)).hom ⊗ₘ A.val (F.objObjPreimageIso (F.obj N)).hom) ≫
        μ Z M N
    rw [tensorHom_def]
    simp only [Category.assoc]
    rw [A.whiskerLeft_val, A.val_whiskerRight_assoc]
    simp [← A.val_comp, preimageTensorIso, tensorHom_def]

end Values

end FurtherTheory
