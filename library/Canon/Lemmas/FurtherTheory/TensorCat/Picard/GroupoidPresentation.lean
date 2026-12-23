/-
The Picard categorical group in terms of module categories and their products.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.Published5.PicardTwoGroup
import Canon.TensorCat.Picard
import Canon.TensorCat.Picard.PicardGroupoid

/-!
# Presentation of the Picard categorical group

The tensor product of the groupoid of module categories is their product, and its invertible
objects are the invertible module categories. So `FurtherTheory.PicardGroupoid` is the categorical
group that `TensorCat.PicardPresentation` describes.

* `FurtherTheory.ModuleGroupoid.invertible_iff`: the invertible objects.
* `FurtherTheory.invertibleModules`: the 2-group of invertible module categories.
* `FurtherTheory.picardGroupoidPresentation`: the presentation.
-/

noncomputable section

namespace FurtherTheory

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory MonoidalCategory

universe w

namespace ModuleGroupoid

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {M N P : ModuleGroupoid k C}

theorem hom_ext {f g : M ⟶ N} (h : Nonempty (rep f ≅ rep g)) : f = g :=
  (homMk_rep f).symm.trans ((Quotient.sound h).trans (homMk_rep g))

theorem nonempty_rep_comp (f : M ⟶ N) (g : N ⟶ P) : Nonempty (rep (f ≫ g) ≅ rep f ≫ rep g) := by
  have h : homMk ((isModuleEquivalence_rep f).comp (isModuleEquivalence_rep g)) = f ≫ g :=
    congrArg₂ (· ≫ ·) (homMk_rep f) (homMk_rep g)
  exact h ▸ nonempty_rep_homMk _

/-- Morphisms join equivalent module categories. -/
theorem nonempty_hom_iff : Nonempty (M ⟶ N) ↔ IsEquivalent M N :=
  ⟨fun ⟨f⟩ => ⟨rep f, isModuleEquivalence_rep f⟩, fun ⟨_, hF⟩ => ⟨homMk hF⟩⟩

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

/-- A module category isomorphic to a tensor product is a product. -/
theorem nonempty_product_of_iso (e : M ⊗ N ≅ P) : Nonempty (Product M N P) :=
  nonempty_product_of_isEquivalent (product M N) (nonempty_hom_iff.1 ⟨e.hom⟩)

/-- **The invertible module categories are the invertible objects.** -/
theorem invertible_iff :
    invertible k C M ↔ ∃ N : ModuleGroupoid k C,
      Nonempty (M ⊗ N ≅ 𝟙_ _) ∧ Nonempty (N ⊗ M ≅ 𝟙_ _) := by
  refine ⟨fun ⟨N, h⟩ => ⟨N, h.elim nonempty_iso_of_product,
    (PicardClosure.nonempty_product_symm h).elim nonempty_iso_of_product⟩, fun ⟨N, ⟨e⟩, _⟩ => ?_⟩
  exact ⟨N, nonempty_product_of_iso e⟩

end ModuleGroupoid

open ModuleGroupoid

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

variable (k C) in
/-- The 2-group of invertible module categories over a braided fusion category `C`. -/
abbrev invertibleModules : BimodClass k C :=
  Published5.picardTwoGroup k C

/-- **The Picard categorical group is presented by the invertible module categories.** -/
def picardGroupoidPresentation :
    (invertibleModules k C).GroupPresentation (PicardGroupoid k C) where
  isCategoricalGroup := inferInstance
  obj X := ⟨X.obj, X.property⟩
  map f := rep f.hom
  map_isEquiv f := ⟨isModuleEquivalence_rep f.hom, (isModuleEquivalence_rep f.hom).2⟩
  map_id X := nonempty_rep_homMk (ModuleProduct.isEquivalence_id X.obj)
  map_comp f g := nonempty_rep_comp f.hom g.hom
  map_injective h := ObjectProperty.hom_ext _ (hom_ext h)
  map_surjective _ hF := ⟨ObjectProperty.homMk (homMk hF.1), nonempty_rep_homMk _⟩
  exists_obj M := ⟨⟨M.1, M.2⟩, 𝟙 M.1.toBimod,
    ModuleProduct.isEquivalence_id M.1, (ModuleProduct.isEquivalence_id M.1).2⟩
  exists_unit := ⟨𝟙 (self C).toBimod, ModuleProduct.isEquivalence_id (self C),
    (ModuleProduct.isEquivalence_id (self C)).2⟩
  tensor X Y := (product X.obj Y.obj).1
  tensor_isComposite X Y := (product X.obj Y.obj).2
  map_tensor f g := (exists_induced _ _ f.hom g.hom).choose_spec
  map_associator X Y Z := (exists_associator X.obj Y.obj Z.obj).choose_spec
  exists_unitor := FinBimodCat.Composite.exists_unitor_equivalence
    (product (self C) (self C)).1 _ (isModuleEquivalence_rep _).2 (selfToRegular C)
    (inferInstanceAs (𝟭 C.carrier).IsEquivalence)

end FurtherTheory

end
