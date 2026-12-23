import Canon.Lemmas.PrTensor.RepVectCentral
import Mathlib.RingTheory.Flat.Basic

/-!
# The image of a monoid element as a monoidal functor of representations

For an element `g` of a monoid `G`, the image of the action of `g` on a representation is a vector
space, which respects tensor products. This monoidal functor is not right exact in general.

* `Published2.CentralRestriction.imageFunctor k g`: the functor.
-/

namespace Published2.CentralRestriction

open CategoryTheory Limits MonoidalCategory TensorProduct

universe u

variable (k : Type u) [Field k] {G : Type} [Monoid G] (g : G)

/-- The image of the action of `g`. -/
def image (V : Action (ModuleCat.{u} k) G) : Submodule k V.V :=
  LinearMap.range (V.ρ g : V.V ⟶ V.V).hom

/-- The image of the action of `g`, as a functor. -/
def imageFunctor : Action (ModuleCat.{u} k) G ⥤ ModuleCat.{u} k where
  obj V := ModuleCat.of k (image k g V)
  map {V W} f := ModuleCat.ofHom (f.hom.hom.restrict fun _ ⟨x, hx⟩ =>
    ⟨f.hom.hom x, hx ▸ congr(ModuleCat.Hom.hom $(f.comm g) x).symm⟩)

/-- The inclusion of the images. -/
def imageι (V : Action (ModuleCat.{u} k) G) : (imageFunctor k g).obj V ⟶ V.V :=
  ModuleCat.ofHom (image k g V).subtype

/-- The inclusion of the images is natural. -/
theorem map_comp_imageι {V W : Action (ModuleCat.{u} k) G} (f : V ⟶ W) :
    (imageFunctor k g).map f ≫ imageι k g W = imageι k g V ≫ f.hom :=
  rfl

instance (V : Action (ModuleCat.{u} k) G) : Mono (imageι k g V) :=
  (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

/-- The image of the action of `g` on a tensor product. -/
noncomputable def imageTensor (V W : Action (ModuleCat.{u} k) G) :
    (imageFunctor k g).obj V ⊗ (imageFunctor k g).obj W ≅ (imageFunctor k g).obj (V ⊗ W) :=
  ((LinearEquiv.ofInjective (mapIncl (image k g V) (image k g W))
    (map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective)).trans
      (.ofEq _ _ ((range_mapIncl _ _).trans (range_map _ _).symm))).toModuleIso

/-- The inclusions respect tensor products. -/
theorem imageTensor_hom_ι (V W : Action (ModuleCat.{u} k) G) :
    (imageTensor k g V W).hom ≫ imageι k g (V ⊗ W) = (imageι k g V ⊗ₘ imageι k g W) :=
  rfl

/-- The image of the action of `g` respects tensor products. -/
noncomputable instance : (imageFunctor k g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (LinearEquiv.ofTop (image k g (𝟙_ _)) LinearMap.range_id).symm.toModuleIso
      μIso := imageTensor k g
      μIso_hom_natural_left f X := by
        rw [← cancel_mono (imageι k g _)]
        ext : 1
        exact TensorProduct.ext' fun _ _ => rfl
      μIso_hom_natural_right X f := by
        rw [← cancel_mono (imageι k g _)]
        ext : 1
        exact TensorProduct.ext' fun _ _ => rfl
      associativity X Y Z := by
        rw [← cancel_mono (imageι k g _)]
        ext : 1
        exact TensorProduct.ext_threefold fun _ _ _ => rfl
      left_unitality X := by
        rw [← cancel_mono (imageι k g _)]
        ext : 1
        exact TensorProduct.ext' fun _ _ => rfl
      right_unitality X := by
        rw [← cancel_mono (imageι k g _)]
        ext : 1
        exact TensorProduct.ext' fun _ _ => rfl }

end Published2.CentralRestriction
