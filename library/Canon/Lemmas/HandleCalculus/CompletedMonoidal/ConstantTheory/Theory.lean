/-
A theory which is once-extendable into a completed symmetric monoidal bicategory.
-/
import Canon.HandleCalculus.ExtendedRestriction
import Canon.Lemmas.Bordism.OfBraided
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.ConstantTheory.Homomorphism
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.EndUnitSwap
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.EndValuesImage
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.EndSwap

/-!
# The trivial theory is once-extendable into linear categories

The trivial theory is the restriction of the constant homomorphism at the unit category of the
completed tensor structure, the endomorphisms of the unit being read as vector spaces by their
values at `1`.

* `Completed.isOnceExtendable_trivial`: the trivial theory is once-extendable there.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat MonoidalCategory Functor.LaxMonoidal
open BordismB

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
-- the structure cells of the restriction are found to be identities by instance search
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace HandleCalculus.CompletedTensor.Completed

variable (k : Type u) [Field k]

/-- The values of endomorphisms of the unit, on the bundled structure. -/
def unitValues :
    EndMonoidal (completedStructure k).toSymMonBicat.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k :=
  (completedStructure k).endValues

instance : (unitValues k).Monoidal :=
  (completedStructure k).endValuesMonoidal (smul_id_one_bijective k)

/-- The scalars as the endomorphisms of `1`. -/
abbrev oneValues : k ≃ₗ[k] (one k ⟶ one k) :=
  (completedStructure k).endValuesOne (smul_id_one_bijective k)

/-- The restriction of the constant homomorphism, read as vector spaces. -/
abbrev constValues : EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k :=
  OnceExtendedTFT.restriction (constHom k (BordismBicat 2)) ⋙ unitValues k

/-- The constant value is the space of scalars. -/
def constValueIso (f : EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit) :
    (constValues k).obj f ≅ 𝟙_ (ModuleCat.{u} k) :=
  (oneValues k).symm.toModuleIso

theorem constValues_map {f g : EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit}
    (η : f ⟶ g) (x : one k ⟶ one k) :
    ((constValues k).map η).hom x = x := by
  change x ≫ (linFunctor (𝟙 (unitCat k))).map (𝟙 (one k)) = x
  exact (congrArg (x ≫ ·) ((linFunctor (𝟙 (unitCat k))).map_id _)).trans (Category.comp_id x)

theorem constValueIso_ε :
    ε (constValues k) ≫ (constValueIso k (𝟙_ _)).hom = 𝟙 (𝟙_ (ModuleCat.{u} k)) := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  have h : EqAlong (onePoint k)
      (ε (OnceExtendedTFT.restriction (constHom k (BordismBicat 2)))) := by
    let e := Bicategory.Equivalence.id (unitCat k)
    change EqAlong (onePoint k)
      ((e.unit ≪≫ Bicategory.whiskerLeftIso e.hom (Bicategory.leftUnitor e.inv).symm).hom ≫
        Bicategory.whiskerLeft e.hom
          (Bicategory.whiskerRight (Iso.refl (𝟙 (unitCat k))).inv e.inv))
    dsimp [e, Bicategory.Equivalence.id]
    infer_instance
  obtain ⟨_, e⟩ := h.out ⟨⟨⟨⟩⟩⟩
  refine (congrArg (oneValues k).symm (?_ : _ = (1 : k) • 𝟙 (one k))).trans
    ((oneValues k).symm_apply_apply (1 : k))
  exact (congrArg (((1 : k) • 𝟙 (one k)) ≫ ·) e).trans (Category.comp_id _)

theorem constValueIso_μ (f g : EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit) :
    μ (constValues k) f g ≫ (constValueIso k (f ⊗ g)).hom =
      ((constValueIso k f).hom ⊗ₘ (constValueIso k g).hom) ≫
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  have h : EqAlong (onePoint k)
      (μ (OnceExtendedTFT.restriction (constHom k (BordismBicat 2))) f g) := by
    let e := Bicategory.Equivalence.id (unitCat k)
    change EqAlong (onePoint k) ((e.endFunctorCompIso (𝟙 (unitCat k)) (𝟙 (unitCat k))).hom ≫
      Bicategory.whiskerLeft e.hom
        (Bicategory.whiskerRight (Bicategory.leftUnitor (𝟙 (unitCat k))).symm.inv e.inv))
    dsimp [e, Bicategory.Equivalence.id, Bicategory.Equivalence.endFunctorCompIso]
    infer_instance
  obtain ⟨_, e⟩ := h.out ⟨⟨⟨⟩⟩⟩
  obtain ⟨a, rfl⟩ := (oneValues k).surjective x
  obtain ⟨b, rfl⟩ := (oneValues k).surjective y
  refine (congrArg (oneValues k).symm (?_ : _ = oneValues k (a * b))).trans
    (((oneValues k).symm_apply_apply (a * b)).trans (congrArg₂ (· * ·)
      ((oneValues k).symm_apply_apply a) ((oneValues k).symm_apply_apply b)).symm)
  refine (congrArg (((b • 𝟙 (one k)) ≫ (a • 𝟙 (one k))) ≫ ·) e).trans ?_
  refine (Category.comp_id _).trans ?_
  change _ = (a * b) • 𝟙 (one k)
  rw [Linear.comp_smul, Category.comp_id, smul_smul]

/-- The trivial theory is once-extendable into the completed tensor structure. -/
theorem isOnceExtendable_trivial :
    IsOnceExtendable
      (TQFT.ofBraided ((Functor.const (ClosedOrientedManifold 3)).obj (𝟙_ (ModuleCat.{u} k)))
        (Functor.constUnitBraided _))
      (completedStructure k).toSymMonBicat := by
  obtain ⟨θ, hθ⟩ := (completedStructure k).exists_unitorsIso (smul_id_one_bijective k)
  have : (unitValues k).Faithful := (completedStructure k).faithful_endValues
  refine ⟨unitValues k, inferInstance,
    (completedStructure k).full_endValues (smul_id_one_bijective k), this,
    .inr ((completedStructure k).essImage_endValues_iff (smul_id_one_bijective k)),
    fun f g => by
      rw [endSwap_eq _ (unitValues k) _ θ]
      exact ModuleCat.hom_ext (TensorProduct.ext' fun x y =>
        CompletedSymMonBicat.endSwap_app_unitObj (smul_id_one_bijective k) f g hθ x y),
    constHom k (BordismBicat 2), fun _ f _ _ => constValueIso k f, ?_, ?_, ?_⟩
  · intro M N f g _ _ _ _ W V _
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg (oneValues k).symm (constValues_map k (TwoBordism.Class.mk V) x)
  · intro _ _
    exact constValueIso_ε k
  · intro M N f g _ _ _ _ _ _ _ _
    exact constValueIso_μ k f g

end HandleCalculus.CompletedTensor.Completed
