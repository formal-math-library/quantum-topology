/-
The dual of a fusion 2-category with respect to a maximal algebra has anisotropic line operators.
-/
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.FreeFull
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.Generation
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.UnitAnisotropy
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ForgetModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MaximalModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ObjectGenerator

/-!
# Endotransformations of the identity of the augmented objects of a largest algebra

For a largest connected étale algebra `A` among the endomorphisms of the unit of a fusion
2-category, split through `z`, and a free retraction of its augmented objects through the
forgetful module 2-functor, the endotransformations of the identity of the augmented objects form
a completely anisotropic braided category.

* `HigherFusion.Reduction.isCompletelyAnisotropic_algModule`: complete anisotropy.
* `HigherFusion.Reduction.exists_inverse_dual_algModule`: so simple objects of the dual are
  invertible.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

/-- An object is a retract of its translate by the unit, and conversely. -/
theorem nonempty_pointRetraction_unit {B : Type*} [Bicategory B] {MC : MonoidalBicategory B}
    {N : Type*} [Bicategory N] (A : ModuleTwoCategory MC N) (J : N) :
    Nonempty (PointRetraction J (A.actObj MC.tensorUnit.unit J)) :=
  nonempty_pointRetraction_of_retract (Retract.ofIso (modAppIso A.unit.unit J))

variable {M : Type u} [Bicategory.{w, v} M] {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
  {MC : MonoidalBicategory M} (hM : IsFusionTwoCategory k MC)
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (A : EndMonoidal MC.tensorUnit.unit) [MonObj A]
  (hA : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ; IsCondensable k A)
  (hmax : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
    ∀ (B : EndMonoidal MC.tensorUnit.unit) [MonObj B], IsCondensable k B → FPdim B ≤ FPdim A)
  {z : M} (Sp : Splitting (monadMul A) (monadUnit A) z)
  [(algModule MC (monadMul A) (monadUnit A)).IsLinear k]

include hM hA hmax in
/-- **The endotransformations of the identity of the augmented objects of a largest algebra are
completely anisotropic.** -/
theorem isCompletelyAnisotropic_algModule
    (R : FreeRetraction k (algModule MC (monadMul A) (monadUnit A)))
    (hforget : R.forget = forgetModule MC (monadMul A) (monadUnit A))
    (hfree : Nonempty (PointRetraction
      (freeAlg MC.tensorUnit _ _ Sp θ (endSwap_monadMul θ A hA))
      (R.free.obj MC.tensorUnit.unit)))
    (θ₁ : (LinearModuleEnd.tensorUnit k (algModule MC (monadMul A) (monadUnit A))).lApp
        (LinearModuleEnd.tensorUnit k (algModule MC (monadMul A) (monadUnit A))).unit ≅
      (LinearModuleEnd.tensorUnit k (algModule MC (monadMul A) (monadUnit A))).rApp
        (LinearModuleEnd.tensorUnit k (algModule MC (monadMul A) (monadUnit A))).unit) :
    letI := UnitBraiding.endSwapBraided
      (LinearModuleEnd.tensorUnit k (algModule MC (monadMul A) (monadUnit A))) θ₁
    IsCompletelyAnisotropic k (EndMonoidal
      (LinearModuleEnd.tensorUnit k (algModule MC (monadMul A) (monadUnit A))).unit) := by
  let T := algMonad A
  let J := freeAlg MC.tensorUnit _ _ Sp θ (endSwap_monadMul θ A hA)
  have hC := hM.isFiniteSemisimpleTwoCategory
  have := (hC.isFiniteSemisimple z z).1
  have : IsPresemisimple (J.obj ⟶ J.obj) := (hC.isFiniteSemisimple z z).1.toIsPresemisimple
  have : Simple (𝟙 J) := (TransMonad.simple_id_iff J).2
    (Sp.simple_id hA.2.2 (monadUnit_ne_zero θ A hA))
  obtain ⟨R₀, ⟨r₀⟩⟩ := exists_objectGenerator hC
  have hz : Retract (𝟙 z) (Sp.G ≫ Sp.F) := ⟨Sp.s, Sp.r, Sp.s_r⟩
  have hJ : ∃ (l : MC.tensorUnit.unit ⟶ R.forget.obj J)
      (r : R.forget.obj J ⟶ MC.tensorUnit.unit),
      Nonempty (Retract (𝟙 (R.forget.obj J)) (r ≫ l)) := by
    rw [hforget]
    exact ⟨Sp.F, Sp.G, ⟨hz⟩⟩
  obtain ⟨l, r, ⟨e⟩⟩ := hJ
  let pr := fun m => (R.nonempty_pointRetraction r₀ hfree.some m).some
  exact isCompletelyAnisotropic_unit k (algModule MC (monadMul A) (monadUnit A)) pr
    (fun c g => R.exists_retract_actHom l r e R₀ c g) θ θ₁ hM
    (isFiniteSemisimpleTwoCategory_alg hM A)
    (fun Y hY => exists_orbit_to_ne_zero MC _ _ Sp θ (endSwap_monadMul θ A hA) (k := k) Y hY) A
    (fun γ => finrank_hom_le_finrank_orbit MC _ _ Sp θ (endSwap_monadMul θ A hA)
      (MonObj.one_mul (X := A)) γ)
    hmax

include hM hA hmax in
/-- **Simple objects of the dual of a largest algebra are invertible.** -/
theorem exists_inverse_dual_algModule
    [LocallyLinear k (LinearModuleEnd k (algModule MC (monadMul A) (monadUnit A)))]
    (hD : IsFusionTwoCategory k
      (LinearModuleEnd.monoidal k (algModule MC (monadMul A) (monadUnit A))))
    (R : FreeRetraction k (algModule MC (monadMul A) (monadUnit A)))
    (hforget : R.forget = forgetModule MC (monadMul A) (monadUnit A))
    (hfree : Nonempty (PointRetraction
      (freeAlg MC.tensorUnit _ _ Sp θ (endSwap_monadMul θ A hA))
      (R.free.obj MC.tensorUnit.unit)))
    (X : LinearModuleEnd k (algModule MC (monadMul A) (monadUnit A))) [Simple (𝟙 X)] :
    ∃ Y, Simple (𝟙 Y) ∧
      Equivalent (LinearModuleEnd k (algModule MC (monadMul A) (monadUnit A)))
        ((LinearModuleEnd.monoidal k (algModule MC (monadMul A) (monadUnit A))).tensorObj Y X)
        (LinearModuleEnd.monoidal k (algModule MC (monadMul A) (monadUnit A))).tensorUnit.unit ∧
      Equivalent (LinearModuleEnd k (algModule MC (monadMul A) (monadUnit A)))
        ((LinearModuleEnd.monoidal k (algModule MC (monadMul A) (monadUnit A))).tensorObj X Y)
        (LinearModuleEnd.monoidal k (algModule MC (monadMul A) (monadUnit A))).tensorUnit.unit := by
  obtain ⟨θ₁⟩ := nonempty_unitorsIso
    (LinearModuleEnd.monoidal k (algModule MC (monadMul A) (monadUnit A)))
  exact exists_inverse_of_completelyAnisotropic hD θ₁
    (isCompletelyAnisotropic_algModule hM θ A hA hmax Sp R hforget hfree θ₁) X

end HigherFusion.Reduction

end
