/-
Pure tensors of families of morphisms.
-/
import Canon.DefectTQFT.RTDefect.RegionCategory
import Mathlib.CategoryTheory.Pi.Monoidal

/-!
# Pure tensors in the linear product of a family

A pure tensor of morphisms is linear in each place, and lax monoidal functors to the factors give
one to the linear product, with pure tensors as values
(`FurtherTheory.RTDefect.FamilyProduct.ofFactors`).
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal

noncomputable section

universe w v u v' u'

namespace FurtherTheory.RTDefect

/-- The tensor product of multiples of two morphisms. -/
theorem smul_tensorHom_smul {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] {X X' Y Y' : A}
    (a b : k) (f : X ⟶ X') (g : Y ⟶ Y') : (a • f) ⊗ₘ (b • g) = a • b • (f ⊗ₘ g) := by
  simp [tensorHom_def, smul_comm a b]

namespace FamilyProduct

variable {k : Type v} [Field k] {J : Type w} {C : J → Type u}
  [∀ j, Category.{v} (C j)] [∀ j, Preadditive (C j)] [∀ j, Linear k (C j)]

/-- A pure tensor is additive in each place. -/
theorem homMk_eq_add {X Y : FamilyProduct k C} {f g h : ∀ j, X.obj j ⟶ Y.obj j} (j : J)
    (hj : f j = g j + h j) (hg : ∀ i, i ≠ j → g i = f i) (hh : ∀ i, i ≠ j → h i = f i) :
    homMk (k := k) f = homMk g + homMk h := by
  classical
  have hf : f = Function.update f j (g j + h j) := by rw [← hj, Function.update_eq_self]
  have hg' : g = Function.update f j (g j) := Function.eq_update_iff.2 ⟨rfl, hg⟩
  have hh' : h = Function.update f j (h j) := Function.eq_update_iff.2 ⟨rfl, hh⟩
  refine (congrArg _ hf).trans (Eq.trans ?_ (congrArg₂ (homMk · + homMk ·) hg' hh').symm)
  exact (PiTensorProduct.tprod k).map_update_add f j _ _

/-- A pure tensor is linear in each place. -/
theorem homMk_eq_smul {X Y : FamilyProduct k C} (a : k) {f g : ∀ j, X.obj j ⟶ Y.obj j} (j : J)
    (hj : f j = a • g j) (hg : ∀ i, i ≠ j → g i = f i) : homMk (k := k) f = a • homMk g := by
  classical
  have hf : f = Function.update f j (a • g j) := by rw [← hj, Function.update_eq_self]
  have hg' : g = Function.update f j (g j) := Function.eq_update_iff.2 ⟨rfl, hg⟩
  refine (congrArg _ hf).trans (Eq.trans ?_ (congrArg (a • homMk ·) hg').symm)
  exact (PiTensorProduct.tprod k).map_update_smul f j _ _

variable [∀ j, MonoidalCategory (C j)] [∀ j, MonoidalPreadditive (C j)]
  [∀ j, MonoidalLinear k (C j)]

/-- The lax monoidal functor to a linear product given by lax monoidal functors to the factors. -/
def ofFactors (k : Type v) [Field k] [∀ j, Linear k (C j)] [∀ j, MonoidalLinear k (C j)]
    {A : Type u'} [Category.{v'} A] [MonoidalCategory A] (T : ∀ j, A ⥤ C j)
    [∀ j, (T j).LaxMonoidal] : LaxMonoidalFunctor A (FamilyProduct k C) where
  obj X := mk fun j => (T j).obj X
  map f := homMk fun j => (T j).map f
  map_id X := congrArg homMk (funext fun j => (T j).map_id X)
  map_comp f g := (congrArg homMk (funext fun j => (T j).map_comp f g)).trans
    (homMk_comp_homMk _ _).symm
  laxMonoidal :=
    { ε := homMk (p := 𝟙_ (FamilyProduct k C)) fun j => ε (T j)
      μ := fun X Y => homMk (p := mk (fun j => (T j).obj X) ⊗ mk fun j => (T j).obj Y)
        fun j => μ (T j) X Y
      μ_natural_left := fun {X Y} f Z => by
        refine (congrArg (· ≫ _) (tensorHomₗ_homMk _ _)).trans ((homMk_comp_homMk _ _).trans
          (Eq.trans (congrArg homMk (funext fun j => ?_)) (homMk_comp_homMk _ _).symm))
        exact (congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ _)).trans
          (μ_natural_left (T j) f Z)
      μ_natural_right := fun {X Y} Z f => by
        refine (congrArg (· ≫ _) (tensorHomₗ_homMk _ _)).trans ((homMk_comp_homMk _ _).trans
          (Eq.trans (congrArg homMk (funext fun j => ?_)) (homMk_comp_homMk _ _).symm))
        exact (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom _ _)).trans
          (μ_natural_right (T j) Z f)
      associativity := fun X Y Z => by
        refine (congrArg₂ (fun a b => a ≫ b) (tensorHomₗ_homMk _ _) (homMk_comp_homMk _ _)).trans
          ((homMk_comp_homMk _ _).trans (Eq.trans (congrArg homMk (funext fun j => ?_))
            ((congrArg (fun a => (α_ _ _ _).hom ≫ a) ((congrArg (· ≫ _)
              (tensorHomₗ_homMk _ _)).trans (homMk_comp_homMk _ _))).trans
                (homMk_comp_homMk _ _)).symm))
        refine (congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ _)).trans
          ((Functor.LaxMonoidal.associativity (T j) X Y Z).trans ?_)
        exact congrArg (fun a => _ ≫ a ≫ _) (MonoidalCategory.id_tensorHom _ _).symm
      left_unitality := fun X => by
        refine Eq.trans (congrArg homMk (funext fun j => ?_))
          ((congrArg₂ (fun a b => a ≫ b) (tensorHomₗ_homMk _ _) (homMk_comp_homMk _ _)).trans
            (homMk_comp_homMk _ _)).symm
        exact (Functor.LaxMonoidal.left_unitality (T j) X).trans
          (congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ _).symm)
      right_unitality := fun X => by
        refine Eq.trans (congrArg homMk (funext fun j => ?_))
          ((congrArg₂ (fun a b => a ≫ b) (tensorHomₗ_homMk _ _) (homMk_comp_homMk _ _)).trans
            (homMk_comp_homMk _ _)).symm
        exact (Functor.LaxMonoidal.right_unitality (T j) X).trans
          (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom _ _).symm) }

end FamilyProduct

end FurtherTheory.RTDefect

end
