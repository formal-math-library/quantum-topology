import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TransferPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionHolonomic
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorAffineSections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.MapPairing
import Canon.Lemmas.LanglandsSatake.ExternalProduct.StructureUnit
import Canon.Lemmas.RingTheory.BaseChangeMapTensor

/-!
# Sections of external products over products of affine opens

The external product of quasi-coherent D-modules is quasi-coherent, and over a product of affine
opens its sections are the tensor product over the field of the sections of the factors, by
`m ⊗ n ↦ m ⊠ n`.

## Main results

* `LanglandsSatake.isQuasicoherentDModule_externalProduct`
* `LanglandsSatake.exists_addEquiv_externalPairing`
* `LanglandsSatake.externalProduct_map_app_externalPairing`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

attribute [local instance] smooth_prod

variable [CharZero k] (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]

/-- **The external product of quasi-coherent D-modules is quasi-coherent.** -/
theorem isQuasicoherentDModule_externalProduct
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule X M)
    (hN : isQuasicoherentDModule Y N) :
    isQuasicoherentDModule (X ⨯ Y) (((externalProduct X Y).obj M).obj N) :=
  (congrArg (isQuasicoherentDModule (X ⨯ Y)) (externalProduct_obj_obj_eq M N)).mpr <|
    isQuasicoherentDModule_tensor (isQuasicoherent_transferPullback (prod.fst : X ⨯ Y ⟶ X) M hM)
      (isQuasicoherent_transferPullback (prod.snd : X ⨯ Y ⟶ Y) N hN)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- An identification with the sections of a module, for an equal module. -/
theorem exists_addEquiv_of_eq {E E₀ : SheafOfModules.{u} (differentialOperatorSheaf X)} (hE : E = E₀)
    {W : X.left.Opens} {A B T : Type u} [AddCommGroup T] {t : A → B → T} {s : A → B → DSections E W}
    {s₀ : A → B → DSections E₀ W} (hs : ∀ a b, HEq (s a b) (s₀ a b))
    (h : ∃ e : T ≃+ DSections E₀ W, ∀ a b, e (t a b) = s₀ a b) :
    ∃ e : T ≃+ DSections E W, ∀ a b, e (t a b) = s a b := by
  subst hE
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun a b => (he a b).trans (eq_of_heq (hs a b)).symm⟩

attribute [local instance] sectionsScalars in
/-- **Sections of an external product over a product of affine opens.** -/
theorem exists_addEquiv_externalPairing
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule X M)
    (hN : isQuasicoherentDModule Y N) {U : X.left.Opens} {V : Y.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    ∃ e : DSections M U ⊗[k] DSections N V ≃+
        DSections (((externalProduct X Y).obj M).obj N)
          ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V),
      ∀ m n, e (m ⊗ₜ n) = (externalPairing X Y M N).app U V m n := by
  let p : X ⨯ Y ⟶ X := prod.fst
  let q : X ⨯ Y ⟶ Y := prod.snd
  let W : (X ⨯ Y).left.Opens := p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V
  have H := isPullback_prod_left X Y
  have hW : IsAffineOpen W := by
    have : IsAffine _ := hU
    have : IsAffine _ := hV
    have : IsAffine _ := isAffineOpen_top (Spec (CommRingCat.of k))
    exact .of_isIso (Scheme.Hom.isPullback_resLE H (US := ⊤) (le_top : V ≤ Y.hom ⁻¹ᵁ ⊤) le_top rfl).isoPullback.hom
  let ι : Γ(X.left, U) ⟶ Γ((X ⨯ Y).left, W) := p.left.appLE U W inf_le_left
  let κ : Γ(Y.left, V) ⟶ Γ((X ⨯ Y).left, W) := q.left.appLE V W inf_le_right
  have hsq : IsPushout (CommRingCat.ofHom (algebraMap k Γ(X.left, U)))
      (CommRingCat.ofHom (algebraMap k Γ(Y.left, V))) ι κ :=
    ((isIso_pushoutSection_iff H (le_top : V ≤ Y.hom ⁻¹ᵁ ⊤) le_top rfl).1
      (isIso_pushoutSection_of_isAffineOpen H _ le_top rfl (isAffineOpen_top _) hV hU)).of_iso (Scheme.ΓSpecIso (CommRingCat.of k)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        ext x
        exact congrArg _ ((Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id_apply x).symm)
      (by
        ext x
        exact congrArg _ ((Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id_apply x).symm) rfl rfl
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  have : ((forgetAction Y).obj N).IsQuasicoherent := hN
  let M' := transferPullback p M
  let N' := transferPullback q N
  let u : Γ((forgetAction X).obj M, U) →+ Γ((forgetAction (X ⨯ Y)).obj M', W) :=
    (restrictDSection M' inf_le_left).comp ((transferUnit p M).app U)
  let v : Γ((forgetAction Y).obj N, V) →+ Γ((forgetAction (X ⨯ Y)).obj N', W) :=
    (restrictDSection N' inf_le_right).comp ((transferUnit q N).app V)
  have hu : ι.hom.IsBaseChangeMap u :=
    (isUniversal_transferUnit p hM).isBaseChangeMap hU hW inf_le_left
  have hv : κ.hom.IsBaseChangeMap v :=
    (isUniversal_transferUnit q hN).isBaseChangeMap hV hW inf_le_right
  let : Module k Γ((forgetAction X).obj M, U) := sectionsScalars X M U
  let : Module k Γ((forgetAction Y).obj N, V) := sectionsScalars Y N V
  have hM' : ∀ (r : k) (m : Γ((forgetAction X).obj M, U)),
      r • m = algebraMap k Γ(X.left, U) r • m := fun r m =>
    (congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op U) =>
      P • (show M.val.obj (op U) from m)) (ClassicalLanglands.mulOn_algebraMap U r)).symm
  have hN' : ∀ (r : k) (n : Γ((forgetAction Y).obj N, V)),
      r • n = algebraMap k Γ(Y.left, V) r • n := fun r n =>
    (congrArg (fun P : (differentialOperatorSheaf Y).obj.obj (op V) =>
      P • (show N.val.obj (op V) from n)) (ClassicalLanglands.mulOn_algebraMap V r)).symm
  let w : Γ((forgetAction X).obj M, U) ⊗[k] Γ((forgetAction Y).obj N, V) →+
      Γ((forgetAction (X ⨯ Y)).obj M', W) ⊗[Γ((X ⨯ Y).left, W)]
        Γ((forgetAction (X ⨯ Y)).obj N', W) :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => u m ⊗ₜ v n)
        fun n n' => by rw [map_add, TensorProduct.tmul_add])
        fun m m' => AddMonoidHom.ext fun n => by
          simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add,
            TensorProduct.add_tmul])
      fun r m n => by
        simp only [AddMonoidHom.mk'_apply]
        rw [hM', hN', hu.map_smul, hv.map_smul, TensorProduct.smul_tmul]
        exact congrArg (fun c : Γ((X ⨯ Y).left, W) => u m ⊗ₜ (c • v n))
          (ConcreteCategory.congr_hom hsq.w r)
  have hw : Function.Bijective w :=
    CommRingCat.bijective_tensor_of_isPushout hsq hM' hN' hu hv w fun _ _ => rfl
  exact exists_addEquiv_of_eq (X ⨯ Y) (externalProduct_obj_obj_eq M N)
    (fun m n => externalPairing_app_heq U V m n) ⟨(AddEquiv.ofBijective w hw).trans (AddEquiv.ofBijective
    (tensorSectionLift M' N' W).toAddMonoidHom
    (bijective_tensorSectionLift (isQuasicoherent_transferPullback p M hM)
      (isQuasicoherent_transferPullback q N hN) hW)), fun _ _ => rfl⟩

/-- The external pairing is natural in the first module. -/
theorem externalProduct_map_app_externalPairing
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ M')
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (U : X.left.Opens) (V : Y.left.Opens)
    (m : DSections M U) (n : DSections N V) :
    ((((externalProduct X Y).map g).app N).val.app
        (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))).hom
        ((externalPairing X Y M N).app U V m n) =
      (externalPairing X Y M' N).app U V ((g.val.app (op U)).hom m) n := by
  have h := externalProduct_map_externalPairing g (𝟙 N) U V m n
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

end LanglandsSatake

end
