/-
The compatibility of left and right lineators.
-/
import Canon.Lemmas.BraidedDualizability.LineatorClosure
import Canon.Published2.BimoduleFunctor
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The compatibility of left and right lineators

The proofs about braided tensor categories consider natural isomorphisms `F (e ⊙ₗ x) ≅ e ⊙ₗ F x` and
`F (x ⊙ᵣ d) ≅ F x ⊙ᵣ d` for a functor `F` between bimodule categories, and the objects `e` at which
they commute (`BraidedDualizability.IsMiddleAt`).  For the isomorphisms of a left and right module
functor they commute at all objects exactly when `F` is an official bimodule functor, and at the
object `e` exactly when it is one over some monoidal full subcategory that contains `e`.

## Main results

* `Published2.Links.BimoduleFunctor.forall_isMiddleAt_iff`: the condition at all objects.
* `Published2.Links.BimoduleFunctor.isMiddleAt_iff`: the condition at one object.
-/

namespace Published2.Links.BimoduleFunctor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe v u

variable {C D M N : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M] [Category.{v} N] [MonoidalLeftAction C N]
  [MonoidalRightAction D N] [TensorCat.BimoduleCategory C D N]

section Subcategory

variable (P : ObjectProperty C) [P.IsMonoidal]

variable (M) in
/-- The action of `C` on `M`, restricted to a monoidal full subcategory. -/
@[instance_reducible]
def leftActionOn : MonoidalLeftAction P.FullSubcategory M where
  actionObj c m := c.obj ⊙ₗ m
  actionHomLeft f m := f.hom ⊵ₗ m
  actionHomRight c _ _ g := c.obj ⊴ₗ g
  actionHom f g := f.hom ⊙ₗₘ g
  actionAssocIso c c' m := αₗ c.obj c'.obj m
  actionUnitIso m := λₗ m
  actionHom_def f g := MonoidalLeftAction.actionHom_def f.hom g
  actionAssocIso_hom_naturality f g h :=
    MonoidalLeftAction.actionAssocIso_hom_naturality f.hom g.hom h
  actionUnitIso_hom_naturality f := MonoidalLeftAction.actionUnitIso_hom_naturality f

attribute [local instance] leftActionOn

variable (D M) in
/-- The bimodule category `M`, restricted to a monoidal full subcategory of `C`. -/
@[instance_reducible]
def bimoduleOn : TensorCat.BimoduleCategory P.FullSubcategory D M where
  middleAssocIso c m d := TensorCat.BimoduleCategory.middleAssocIso c.obj m d
  middleAssocIso_hom_naturality f g h :=
    TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f.hom g h
  pentagon_left c c' m d := TensorCat.BimoduleCategory.pentagon_left c.obj c'.obj m d
  pentagon_right c m d d' := TensorCat.BimoduleCategory.pentagon_right c.obj m d d'
  triangle_left m d := TensorCat.BimoduleCategory.triangle_left m d
  triangle_right c m := TensorCat.BimoduleCategory.triangle_right c.obj m

/-- A left module functor over `C` is one over every monoidal full subcategory. -/
@[instance_reducible]
def leftLinearOn (F : M ⥤ N) [F.LeftLinear C] : F.LeftLinear P.FullSubcategory where
  μₗ c m := μₗ F c.obj m
  μₗ_naturality_left f m := μₗ_naturality_left F f.hom m
  μₗ_naturality_right c _ _ g := μₗ_naturality_right F c.obj g
  μₗ_associativity c c' m := μₗ_associativity F c.obj c'.obj m
  μₗ_unitality m := μₗ_unitality (C := C) F m
  δₗ c m := δₗ F c.obj m
  δₗ_naturality_left f m := δₗ_naturality_left F f.hom m
  δₗ_naturality_right c _ _ g := δₗ_naturality_right F c.obj g
  δₗ_associativity c c' m := δₗ_associativity F c.obj c'.obj m
  δₗ_unitality_inv m := δₗ_unitality_inv (C := C) F m
  μₗ_comp_δₗ c m := Functor.LeftLinear.μₗ_comp_δₗ F c.obj m
  δₗ_comp_μₗ c m := Functor.LeftLinear.δₗ_comp_μₗ F c.obj m

end Subcategory

variable (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D]

/-- The left and the right isomorphisms of a module functor commute at the unit object. -/
theorem isMiddleAt_unit :
    BraidedDualizability.IsMiddleAt (γ := fun c m => (Functor.LeftLinear.μₗIso F c m).symm)
      (fun m (d : D) => (Functor.RightLinear.μᵣIso F m d).symm) (𝟙_ C) := by
  intro m d
  change δᵣ F (𝟙_ C ⊙ₗ m) d ≫ δₗ F (𝟙_ C) m ⊵ᵣ d ≫ _ =
    F.map _ ≫ δₗ F (𝟙_ C) (m ⊙ᵣ d) ≫ _ ⊴ₗ δᵣ F m d
  rw [← cancel_mono (λₗ (F.obj m ⊙ᵣ d)).hom]
  simp only [Category.assoc, TensorCat.BimoduleCategory.triangle_left]
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc, ← F.map_comp_assoc,
    TensorCat.BimoduleCategory.triangle_left, δᵣ_naturality_left,
    ← MonoidalRightAction.comp_actionHomLeft, δₗ_unitality_hom]

/-- **The left and the right isomorphisms of a module functor commute at all objects exactly when it
is a bimodule functor.** -/
theorem forall_isMiddleAt_iff :
    (∀ c : C, BraidedDualizability.IsMiddleAt
        (γ := fun c m => (Functor.LeftLinear.μₗIso F c m).symm)
        (fun m (d : D) => (Functor.RightLinear.μᵣIso F m d).symm) c) ↔
      BimoduleFunctor.IsCompatible C D F :=
  forall₃_congr fun _ _ _ => eq_comm

attribute [local instance] leftActionOn bimoduleOn leftLinearOn in
/-- **The left and the right isomorphisms of a module functor commute at an object exactly when it
is a bimodule functor over some monoidal full subcategory that contains the object**, for every
functor between bimodule categories that is a left and a right module functor. -/
theorem isMiddleAt_iff (c : C) :
    BraidedDualizability.IsMiddleAt (γ := fun c m => (Functor.LeftLinear.μₗIso F c m).symm)
        (fun m (d : D) => (Functor.RightLinear.μᵣIso F m d).symm) c ↔
      ∃ (P : ObjectProperty C) (_ : P.IsMonoidal), P c ∧
        BimoduleFunctor.IsCompatible P.FullSubcategory D F := by
  constructor
  · intro h
    refine ⟨fun x => BraidedDualizability.IsMiddleAt
      (γ := fun c m => (Functor.LeftLinear.μₗIso F c m).symm)
      (fun m (d : D) => (Functor.RightLinear.μᵣIso F m d).symm) x,
      { prop_unit := isMiddleAt_unit F
        prop_tensor := fun X Y hX hY => BraidedDualizability.IsMiddleAt.tensor _
          ⟨fun f x => δₗ_naturality_left F f x, fun c _ _ g => δₗ_naturality_right F c g⟩
          (fun g d => δᵣ_naturality_left F g d) (fun x => δₗ_associativity F X Y x) hX hY }, h,
      fun x m d => (x.property m d).symm⟩
  · rintro ⟨P, hP, hc, h⟩ m d
    exact (h ⟨c, hc⟩ m d).symm

end Published2.Links.BimoduleFunctor
