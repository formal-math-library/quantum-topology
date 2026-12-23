/-
The free module functor of a transparent connected étale algebra in a braided fusion category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.TransparentAlgebra
import Canon.Lemmas.TensorCat.LocalModule.BosonFusion
import Canon.Lemmas.TensorCat.WittGroup.CondensationStep

/-!
# Free modules over transparent algebras

Let `A` be a transparent connected étale algebra of a braided fusion category `E`. Every `A`-module
is local, so the modules form a braided fusion category, and the free module functor to it is
braided, hits every object up to quotients and is left adjoint to the forgetful functor.

* `FurtherProofs.EmergentFermions.exists_free_functor`: these facts.
* `FurtherProofs.EmergentFermions.exists_anisotropic_functor`: for a largest such algebra, the
  unit object is the only transparent connected étale algebra of the new category.
-/

open CategoryTheory MonoidalCategory Limits TensorCat

universe v u v' u'

namespace FurtherProofs.EmergentFermions

variable (k : Type v) [Field k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsFusion k E]

include k in
/-- The free module functor of a transparent connected étale algebra. -/
theorem exists_free_functor (A : E) [MonObj A] [IsCommMonObj A] (hA : IsCondensable k A)
    (h : ∀ X : E, Centralize X A) :
    ∃ (S : Type (max u v)) (_ : Category.{v} S) (_ : Preadditive S) (_ : Linear k S)
      (_ : MonoidalCategory S) (_ : BraidedCategory S) (_ : IsFusion k S) (F : E ⥤ S)
      (_ : F.Braided), F.Additive ∧ F.Linear k ∧
        (∀ Y : S, ∃ X : E, Nonempty (Retract Y (F.obj X))) ∧
        ∀ X : E, Module.finrank k (X ⟶ A) = Module.finrank k (F.obj X ⟶ 𝟙_ S) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  have := IsMultitensor.hasCoequalizers k E
  have : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have hS : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isCondensable k A hA fun N => h N.X
  refine ⟨LocalMod A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hS,
    LocalMod.freeFunctor (𝟭 E) h, inferInstance, inferInstance, inferInstance, fun N => ?_,
    fun X => ?_⟩
  · obtain ⟨i, r, hir⟩ := LocalMod.exists_retract_free hA.2.1 N (h N.X)
    exact ⟨N.X, ⟨⟨i, r, hir⟩⟩⟩
  · let l : ((LocalMod.freeFunctor (𝟭 E) h).obj X ⟶ 𝟙_ (LocalMod A)) ≃ₗ[k] (X ⟶ A) :=
      { toFun := fun g => LocalMod.freeFunctorGen (𝟭 E) h X ≫ g.1
        invFun := fun g => LocalMod.freeFunctorDesc (𝟭 E) h (𝟙_ (LocalMod A)) g
        map_add' := fun g g' => Preadditive.comp_add ..
        map_smul' := fun r g => Linear.comp_smul ..
        left_inv := fun g =>
          LocalMod.freeFunctor_hom_ext _ _ (LocalMod.freeFunctorGen_desc _ _ _ _)
        right_inv := fun g =>
          LocalMod.freeFunctorGen_desc (d := X) (𝟭 E) h (𝟙_ (LocalMod A)) g }
    exact l.finrank_eq.symm

/-- A braided fusion category has a braided functor, surjective up to retracts, to a braided fusion
category whose only transparent connected étale algebra is the unit object.  No braided functor goes
to a smaller category. -/
theorem exists_anisotropic_functor [IsAlgClosed k] [CharZero k] :
    ∃ (A : E) (_ : MonObj A) (S : Type (max u v)) (_ : Category.{v} S) (_ : Preadditive S)
      (_ : Linear k S) (_ : MonoidalCategory S) (_ : BraidedCategory S) (_ : IsFusion k S)
      (F : E ⥤ S) (_ : F.Braided), IsCondensable k A ∧ F.Additive ∧ F.Linear k ∧
        (∀ Y : S, ∃ X : E, Nonempty (Retract Y (F.obj X))) ∧
        (∀ X : E, Module.finrank k (X ⟶ A) = Module.finrank k (F.obj X ⟶ 𝟙_ S)) ∧
        (∀ (B : S) [MonObj B], IsCondensable k B → (∀ Y, Centralize Y B) → Nonempty (B ≅ 𝟙_ S)) ∧
        ∀ (Q : Type u') [Category.{v'} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
          [BraidedCategory Q] [IsFusion k Q] (Φ : E ⥤ Q) [Φ.Braided] [Φ.Additive] [Φ.Linear k],
          FPdimCat k S ≤ FPdimCat k Q := by
  obtain ⟨A, _, hA, hAt, hmax⟩ := exists_isCondensable_transparent k (B := E)
  have : IsCommMonObj A := hA.1
  obtain ⟨S, _, _, _, _, _, _, F, _, _, _, hF, hFA⟩ :=
    exists_free_functor k A hA fun X => (hAt X).symm
  have hdim := FPdimCat_eq_mul_FPdim_of_surjective k F A hFA fun Y _ => by
    obtain ⟨X, ⟨r⟩⟩ := hF Y
    exact ⟨X, r.r, fun h => id_nonzero Y (by rw [← r.retract, h, comp_zero])⟩
  refine ⟨A, inferInstance, S, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F, inferInstance, hA, inferInstance, inferInstance, hF, hFA,
    fun B _ hB hBt => ?_, fun Q _ _ _ _ _ _ Φ _ _ _ => le_FPdimCat_of_transparent k hmax hdim Φ⟩
  have : IsCommMonObj B := hB.1
  obtain ⟨S', _, _, _, _, _, _, F', _, _, _, hF', hFB⟩ := exists_free_functor k B hB hBt
  have hdim' := FPdimCat_eq_mul_FPdim_of_surjective k F' B hFB fun Y _ => by
    obtain ⟨X, ⟨r⟩⟩ := hF' Y
    exact ⟨X, r.r, fun h => id_nonzero Y (by rw [← r.retract, h, comp_zero])⟩
  have h1 := le_FPdimCat_of_transparent k hmax hdim (F ⋙ F')
  have h2 := zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion k S')
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have h3 : FPdim B < 2 := by
    rw [hdim'] at h1
    nlinarith
  exact ⟨(exists_isMonHom_iso_unit_of_FPdim_lt_two k hB.2.2 h3).choose⟩

end FurtherProofs.EmergentFermions
