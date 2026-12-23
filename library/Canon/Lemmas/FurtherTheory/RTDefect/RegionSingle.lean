/-
The families over one region.
-/
import Canon.DefectTQFT.RTDefect.RegionCategory

/-!
# Families over one region

The linear product over one region is the category of the region.
-/

open CategoryTheory MonoidalCategory TensorCat PiTensorProduct
open scoped TensorProduct

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type} {C : ι → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]

/-- The place of the only region. -/
abbrev onlyPlace (i : ι) : ({i} : Finset ι) :=
  ⟨i, Finset.mem_singleton_self i⟩

/-- The morphisms of families over one region are those of its category. -/
def memberHom (i : ι) (p q : FamilyProduct k fun l : ({i} : Finset ι) => C l) :
    (p ⟶ q) ≃ₗ[k] (p.obj (onlyPlace i) ⟶ q.obj (onlyPlace i)) :=
  subsingletonEquiv (s := fun l => p.obj l ⟶ q.obj l) (onlyPlace i)

/-- A pure tensor over one region is its only member. -/
@[simp]
theorem memberHom_homMk (i : ι) {p q : FamilyProduct k fun l : ({i} : Finset ι) => C l}
    (f : ∀ l, p.obj l ⟶ q.obj l) : memberHom i p q (FamilyProduct.homMk f) = f (onlyPlace i) :=
  subsingletonEquiv_apply_tprod _ f

variable (k C) in
/-- The functor that takes the only member of a family over one region. -/
def member (i : ι) : FamilyProduct k (fun l : ({i} : Finset ι) => C l) ⥤ C i where
  obj p := p.obj (onlyPlace i)
  map {p q} s := memberHom i p q s
  map_id p := memberHom_homMk i fun l => 𝟙 (p.obj l)
  map_comp {p q r} s t := by
    induction s using FamilyProduct.hom_induction with
    | add s s' hs hs' => rw [Preadditive.add_comp, map_add, hs, hs', map_add, Preadditive.add_comp]
    | smul_homMk a f =>
      induction t using FamilyProduct.hom_induction with
      | add t t' ht ht' =>
        rw [Preadditive.comp_add, map_add, ht, ht', map_add, Preadditive.comp_add]
      | smul_homMk b g =>
        rw [Linear.smul_comp, Linear.comp_smul, FamilyProduct.homMk_comp_homMk, map_smul, map_smul,
          map_smul, map_smul, Linear.smul_comp, Linear.comp_smul, memberHom_homMk,
          memberHom_homMk, memberHom_homMk]

instance member_additive (i : ι) : (member k C i).Additive where
  map_add {p q s t} := (memberHom i p q).map_add s t

instance member_linear (i : ι) : (member k C i).Linear k where
  map_smul {p q} s a := (memberHom i p q).map_smul a s

instance member_full (i : ι) : (member k C i).Full where
  map_surjective {p q} := (memberHom i p q).surjective

instance member_faithful (i : ι) : (member k C i).Faithful where
  map_injective {p q} := (memberHom i p q).injective

/-- Every object of the category of the region is the member of a family. -/
theorem exists_member_eq (i : ι) (X : C i) : ∃ p, (member k C i).obj p = X :=
  ⟨fun l => cast (congrArg C (Finset.mem_singleton.1 l.2).symm) X, by exact cast_eq rfl X⟩

section Monoidal

variable [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)]

/-- The only member of a tensor product of morphisms is the tensor product of their members. -/
theorem memberHom_tensorHom (i : ι) {p q p' q' : FamilyProduct k fun l : ({i} : Finset ι) => C l}
    (s : p ⟶ q) (t : p' ⟶ q') :
    memberHom i (p ⊗ p') (q ⊗ q') (FamilyProduct.tensorHomₗ _ _ _ _ s t) =
      memberHom i p q s ⊗ₘ memberHom i p' q' t := by
  change _ = tensorHomₗ k _ _ _ _ (memberHom i p q s) (memberHom i p' q' t)
  induction s using FamilyProduct.hom_induction with
  | add s s' hs hs' =>
    rw [map_add, LinearMap.add_apply, map_add, hs, hs', map_add, map_add, LinearMap.add_apply]
  | smul_homMk a f =>
    induction t using FamilyProduct.hom_induction with
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]
    | smul_homMk b g =>
      rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul,
        map_smul, map_smul, LinearMap.smul_apply, FamilyProduct.tensorHomₗ_homMk, memberHom_homMk,
        memberHom_homMk, memberHom_homMk]
      rfl

/-- The functor that takes the only member is monoidal, with identities as structure morphisms. -/
instance memberMonoidal (i : ι) : (member k C i).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (C i))
      μIso p q := Iso.refl (p.obj (onlyPlace i) ⊗ q.obj (onlyPlace i))
      μIso_hom_natural_left {p q} s r := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Eq.trans ?_ (memberHom_tensorHom i s (𝟙 r)).symm
        exact (tensorHom_id _ _).symm.trans
          (congrArg (_ ⊗ₘ ·) ((member k C i).map_id r).symm)
      μIso_hom_natural_right {p q} r s := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Eq.trans ?_ (memberHom_tensorHom i (𝟙 r) s).symm
        exact (id_tensorHom _ _).symm.trans
          (congrArg (· ⊗ₘ _) ((member k C i).map_id r).symm)
      associativity p q r := by
        refine (congrArg (fun x => _ ≫ _ ≫ x)
          (memberHom_homMk i fun l => (α_ (p.obj l) (q.obj l) (r.obj l)).hom)).trans ?_
        exact show 𝟙 (p.obj (onlyPlace i) ⊗ q.obj (onlyPlace i)) ▷ r.obj (onlyPlace i) ≫ 𝟙 _ ≫
          (α_ _ _ _).hom = (α_ _ _ _).hom ≫
            p.obj (onlyPlace i) ◁ 𝟙 (q.obj (onlyPlace i) ⊗ r.obj (onlyPlace i)) ≫ 𝟙 _ by simp
      left_unitality p := by
        refine Eq.trans ?_ (congrArg (fun x => _ ≫ _ ≫ x)
          (memberHom_homMk i fun l => (λ_ (p.obj l)).hom)).symm
        exact show (λ_ _).hom = 𝟙 (𝟙_ (C i)) ▷ p.obj (onlyPlace i) ≫ 𝟙 _ ≫ (λ_ _).hom by simp
      right_unitality p := by
        refine Eq.trans ?_ (congrArg (fun x => _ ≫ _ ≫ x)
          (memberHom_homMk i fun l => (ρ_ (p.obj l)).hom)).symm
        exact show (ρ_ _).hom = p.obj (onlyPlace i) ◁ 𝟙 (𝟙_ (C i)) ≫ 𝟙 _ ≫ (ρ_ _).hom by simp }

/-- The functor that takes the only member is braided. -/
instance memberBraided [∀ i, BraidedCategory (C i)] (i : ι) : (member k C i).Braided where
  braided _ _ := (Category.id_comp _).trans
    ((memberHom_homMk i _).trans (Category.comp_id _).symm)

end Monoidal

/-- The twist of a family over one region is that of its member. -/
theorem member_map_twist (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)) (i : ι)
    (p : FamilyProduct k fun l : ({i} : Finset ι) => C l) :
    (member k C i).map ((FamilyProduct.twist fun l : ({i} : Finset ι) => θ l).hom.app p) =
      (θ i).hom.app ((member k C i).obj p) :=
  memberHom_homMk i _

end FurtherTheory.RTDefect

end
