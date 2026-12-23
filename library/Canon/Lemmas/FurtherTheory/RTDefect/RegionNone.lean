/-
The families over no region.
-/
import Canon.DefectTQFT.RTDefect.RegionCategory

/-!
# Families over no region

The linear product over no region has one object, whose endomorphisms are the scalars: it is the
full subcategory of the unit of every linear monoidal category whose unit has scalar endomorphisms.
-/

open CategoryTheory MonoidalCategory TensorCat PiTensorProduct
open scoped TensorProduct

noncomputable section

universe v u u'

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type} {C : ι → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]

/-- The morphisms of families over no region are the scalars. -/
def scalarHom (p q : FamilyProduct k fun l : (∅ : Finset ι) => C l) : (p ⟶ q) ≃ₗ[k] k :=
  isEmptyEquiv _

/-- A pure tensor over no region is the scalar `1`. -/
@[simp]
theorem scalarHom_homMk {p q : FamilyProduct k fun l : (∅ : Finset ι) => C l}
    (f : ∀ l, p.obj l ⟶ q.obj l) : scalarHom p q (FamilyProduct.homMk f) = 1 :=
  isEmptyEquiv_apply_tprod _ f

/-- Scalars multiply under composition. -/
theorem scalarHom_comp {p q r : FamilyProduct k fun l : (∅ : Finset ι) => C l} (s : p ⟶ q)
    (t : q ⟶ r) : scalarHom p r (s ≫ t) = scalarHom p q s * scalarHom q r t := by
  induction s using FamilyProduct.hom_induction with
  | add s s' hs hs' => rw [Preadditive.add_comp, map_add, hs, hs', map_add, add_mul]
  | smul_homMk a f =>
    induction t using FamilyProduct.hom_induction with
    | add t t' ht ht' => rw [Preadditive.comp_add, map_add, ht, ht', map_add, mul_add]
    | smul_homMk b g =>
      rw [Linear.smul_comp, Linear.comp_smul, FamilyProduct.homMk_comp_homMk]
      simp

variable (k C) in
/-- The functor from the families over no region that takes the value `𝟙_ D`. -/
def units (D : Type u') [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    FamilyProduct k (fun l : (∅ : Finset ι) => C l) ⥤ D where
  obj _ := 𝟙_ D
  map {p q} s := scalarHom p q s • 𝟙 (𝟙_ D)
  map_id p := by rw [FamilyProduct.id_eq, scalarHom_homMk, one_smul]
  map_comp {p q r} s t := by
    rw [scalarHom_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id]

section Units

variable {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

instance units_additive : (units k C D).Additive where
  map_add {p q s t} := (congrArg (· • 𝟙 (𝟙_ D)) (map_add (scalarHom p q) s t)).trans
    (add_smul _ _ (𝟙 (𝟙_ D)))

instance units_linear : (units k C D).Linear k where
  map_smul {p q} s a := (congrArg (· • 𝟙 (𝟙_ D)) (map_smul (scalarHom p q) a s)).trans
    (smul_assoc a _ (𝟙 (𝟙_ D)))

/-- The functor is full when the endomorphisms of the unit are scalars. -/
theorem units_full (h : Function.Surjective (algebraMap k (End (𝟙_ D)))) :
    (units k C D).Full where
  map_surjective {p q} f := by
    obtain ⟨a, rfl⟩ := h f
    exact ⟨(scalarHom p q).symm a,
      (congrArg (· • 𝟙 (𝟙_ D)) ((scalarHom p q).apply_symm_apply a)).trans
        (Algebra.algebraMap_eq_smul_one (A := End (𝟙_ D)) a).symm⟩

/-- The functor is faithful when scalars act faithfully on the unit. -/
theorem units_faithful (h : Function.Injective (algebraMap k (End (𝟙_ D)))) :
    (units k C D).Faithful where
  map_injective {p q _ _} hs := (scalarHom p q).injective <| h <|
    (Algebra.algebraMap_eq_smul_one (A := End (𝟙_ D)) _).trans
      (hs.trans (Algebra.algebraMap_eq_smul_one (A := End (𝟙_ D)) _).symm)

variable [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)]

/-- Scalars multiply under tensor products. -/
theorem scalarHom_tensorHom {p q p' q' : FamilyProduct k fun l : (∅ : Finset ι) => C l}
    (s : p ⟶ q) (t : p' ⟶ q') :
    scalarHom (p ⊗ p') (q ⊗ q') (FamilyProduct.tensorHomₗ _ _ _ _ s t) =
      scalarHom p q s * scalarHom p' q' t := by
  induction s using FamilyProduct.hom_induction with
  | add s s' hs hs' => rw [map_add, LinearMap.add_apply, map_add, hs, hs', map_add, add_mul]
  | smul_homMk a f =>
    induction t using FamilyProduct.hom_induction with
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, mul_add]
    | smul_homMk b g =>
      rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul,
        FamilyProduct.tensorHomₗ_homMk]
      simp [mul_comm]

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The constant functor is monoidal. -/
instance unitsMonoidal : (units k C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ D)
      μIso _ _ := λ_ (𝟙_ D)
      μIso_hom_natural_left {p q} s r := by
        have h : scalarHom _ _ (s ▷ r) = scalarHom p q s := (scalarHom_tensorHom s (𝟙 r)).trans
          ((congrArg (_ * ·) (scalarHom_homMk _)).trans (mul_one _))
        change (scalarHom p q s • 𝟙 (𝟙_ D)) ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom =
          (λ_ (𝟙_ D)).hom ≫ (scalarHom (p ⊗ r) (q ⊗ r) (s ▷ r) • 𝟙 (𝟙_ D))
        rw [h]
        simp
      μIso_hom_natural_right {p q} r s := by
        have h : scalarHom _ _ (r ◁ s) = scalarHom p q s := (scalarHom_tensorHom (𝟙 r) s).trans
          ((congrArg (· * _) (scalarHom_homMk _)).trans (one_mul _))
        change 𝟙_ D ◁ (scalarHom p q s • 𝟙 (𝟙_ D)) ≫ (λ_ (𝟙_ D)).hom =
          (λ_ (𝟙_ D)).hom ≫ (scalarHom (r ⊗ p) (r ⊗ q) (r ◁ s) • 𝟙 (𝟙_ D))
        rw [h]
        simp
      associativity p q r := by
        have h : (units k C D).map (α_ p q r).hom = 𝟙 (𝟙_ D) :=
          (congrArg (· • 𝟙 (𝟙_ D)) (scalarHom_homMk _)).trans (one_smul _ _)
        rw [h]
        change (λ_ (𝟙_ D)).hom ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) =
          (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
        simp [unitors_equal]
      left_unitality p := by
        have h : (units k C D).map (λ_ p).hom = 𝟙 (𝟙_ D) :=
          (congrArg (· • 𝟙 (𝟙_ D)) (scalarHom_homMk _)).trans (one_smul _ _)
        rw [h]
        change (λ_ (𝟙_ D)).hom = 𝟙 (𝟙_ D) ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D)
        simp
      right_unitality p := by
        have h : (units k C D).map (ρ_ p).hom = 𝟙 (𝟙_ D) :=
          (congrArg (· • 𝟙 (𝟙_ D)) (scalarHom_homMk _)).trans (one_smul _ _)
        rw [h]
        change (ρ_ (𝟙_ D)).hom = 𝟙_ D ◁ 𝟙 (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D)
        simp [unitors_equal] }

/-- The constant functor is braided. -/
instance unitsBraided [∀ i, BraidedCategory (C i)] [BraidedCategory D] :
    (units k C D).Braided where
  braided p q := by
    have h : (units k C D).map (β_ p q).hom = 𝟙 (𝟙_ D) :=
      (congrArg (· • 𝟙 (𝟙_ D)) (scalarHom_homMk _)).trans (one_smul _ _)
    rw [h]
    change (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) = (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
    rw [Category.comp_id, braiding_leftUnitor, unitors_equal]

end Units

end FurtherTheory.RTDefect

end
