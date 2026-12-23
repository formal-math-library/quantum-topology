/-
Fusion categories from rigid monoidal categories with semisimple underlying linear category.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.KongZheng.ProductPresentation
import Canon.Lemmas.TensorCat.LocallyFinite
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Fusion categories from rigid monoidal categories

A rigid monoidal category `B` with an equivalence `F` to a semisimple finite abelian linear
category becomes a fusion category on the objects of the latter when its unit is not zero and
tensoring with an object carries multiples under `F` to multiples: additivity of the tensor
product is automatic, tensoring being a left adjoint.

* `HigherFusion.exists_isFusionCat_of_rigid`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

namespace HigherFusion

universe w

variable {B : Type w} [Category.{0} B] [MonoidalCategory B] {M : Type 1} [Category.{0} M]
  [Preadditive M] [Linear ℂ M]

/-- A rigid monoidal category with a semisimple finite linear structure, carried along an
equivalence, is a fusion category. -/
theorem exists_isFusionCat_of_rigid (hr : Nonempty (RigidCategory B)) [IsFiniteAbelian ℂ M]
    [IsSemisimple M] (F : B ⥤ M) [F.IsEquivalence]
    (hl : ∀ (X : B) {Y Y' : B} (η θ : Y ⟶ Y') (z : ℂ), F.map θ = z • F.map η →
      F.map (X ◁ θ) = z • F.map (X ◁ η) ∧ F.map (θ ▷ X) = z • F.map (η ▷ X))
    (h1 : ¬IsZero (F.obj (𝟙_ B))) :
    ∃ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ ∧ ∃ (H : B ⥤ Φ.carrier) (_ : H.Monoidal),
      H.IsEquivalence ∧ ∀ {Y Y' : B} (η θ : Y ⟶ Y') (z : ℂ),
        F.map θ = z • F.map η → H.map θ = z • H.map η := by
  let e := F.asEquivalence
  let _ : MonoidalCategory M := Monoidal.transport e
  let hM : e.functor.Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported e).functor.Monoidal)
  obtain ⟨rM⟩ : Nonempty (RigidCategory M) := nonempty_rigidCategory_of_equivalence e hr
  have : HasFiniteBiproducts M := IsLocallyFinite.hasFiniteBiproducts ℂ M
  have : HasBinaryBiproducts M := hasBinaryBiproducts_of_finite_biproducts M
  have additive : ∀ {L R : M ⥤ M}, (L ⊣ R) → L.Additive := fun {L R} adj => by
    have : L.IsLeftAdjoint := adj.isLeftAdjoint
    have : PreservesColimitsOfSize.{0, 0} L := adj.leftAdjoint_preservesColimits
    have : PreservesBinaryBiproducts L := by
      apply preservesBinaryBiproducts_of_preservesBinaryCoproducts
    apply Functor.additive_of_preservesBinaryBiproducts
  have hL : ∀ X : M, (tensorLeft X).Additive := fun X => additive (tensorLeftAdjunction (ᘁX) X)
  have hR : ∀ X : M, (tensorRight X).Additive := fun X => additive (tensorRightAdjunction X (Xᘁ))
  have : MonoidalPreadditive M :=
    { whiskerLeft_zero := fun {X _ _} => (tensorLeft X).map_zero _ _
      zero_whiskerRight := fun {X _ _} => (tensorRight X).map_zero _ _
      whiskerLeft_add := fun {X _ _} _ _ => (tensorLeft X).map_add
      add_whiskerRight := fun {X _ _} _ _ => (tensorRight X).map_add }
  have key : ∀ {X Y : M} (f : X ⟶ Y) (z : ℂ),
      F.map (e.inverse.map (z • f)) = z • F.map (e.inverse.map f) := fun f z => by
    change e.functor.map _ = z • e.functor.map _
    rw [e.fun_inv_map, e.fun_inv_map, Linear.smul_comp, Linear.comp_smul]
  have : MonoidalLinear ℂ M :=
    { whiskerLeft_smul := fun X {_ _} z f => (hl _ _ _ z (key f z)).1
      smul_whiskerRight := fun z {_ _} f X => (hl _ _ _ z (key f z)).2 }
  let Φ : FinTensorCat.{0, 0, 1} ℂ :=
    { carrier := M
      isFiniteAbelian := inferInstance
      tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid ℂ M ⟨rM⟩
      rigid := ⟨rM⟩ }
  have : IsSemisimple Φ.carrier := inferInstanceAs (IsSemisimple M)
  exact ⟨Φ, ⟨Φ.isMultifusion_of_isSemisimple, h1⟩, e.functor, hM,
    inferInstanceAs e.functor.IsEquivalence, fun _ _ _ h => h⟩

end HigherFusion

end
