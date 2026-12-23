import Canon.Lemmas.ClassicalLanglands.Coherent.FlatSections
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkLocalizationCriterion
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorSection

/-!
# Sections of a tensor product over the functions on an affine open

The tensor product over the functions of two quasi-coherent D-modules is quasi-coherent and over an
affine open its sections are the tensor product of the sections, as they localise to the tensor
products of the stalks.

## Main results

* `LanglandsSatake.bijective_tensorSectionLift`, `LanglandsSatake.isQuasicoherentDModule_tensor`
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

section Tensor

variable {Z : Over (Spec (CommRingCat.of k))}
  (P Q : SheafOfModules.{u} (differentialOperatorSheaf Z))

/-- `m ⊗ n ↦ m ⊗ n` from the tensor product over the functions on an open to the sections of the
tensor product over the functions. -/
def tensorSectionLift (U : Z.left.Opens) :
    Γ((forgetAction Z).obj P, U) ⊗[Γ(Z.left, U)] Γ((forgetAction Z).obj Q, U) →ₗ[Γ(Z.left, U)]
      Γ((forgetAction Z).obj (tensorOverFunctions P Q), U) :=
  TensorProduct.lift (LinearMap.mk₂ Γ(Z.left, U) (fun m n => sectionTensor P Q U m n)
    (fun m m' n => DFunLike.congr_fun (map_add (sectionTensor P Q U) m m') n)
    (fun a m n => sectionTensor_functionSMul_left a m n)
    (fun m n n' => map_add (sectionTensor P Q U m) n n')
    fun a m n => sectionTensor_functionSMul_right a m n)

theorem tensorSectionLift_tmul {U : Z.left.Opens} (m : DSections P U) (n : DSections Q U) :
    tensorSectionLift P Q U ((show Γ((forgetAction Z).obj P, U) from m) ⊗ₜ
      (show Γ((forgetAction Z).obj Q, U) from n)) = sectionTensor P Q U m n :=
  rfl

variable {P Q}

/-- The germs at a point of an affine open of the sections of a quasi-coherent module are their
localisation, for the action of the functions through operators. -/
theorem isLocalizedModule_moduleGerm (hP : isQuasicoherentDModule Z P) {U : Z.left.Opens}
    (hU : IsAffineOpen U) {x : Z.left} (hx : x ∈ U) :
    letI : Module Γ(Z.left, U) (stalkObj P.val x) :=
      Module.compHom _ (Z.left.presheaf.germ U x hx).hom
    ∃ g : Γ((forgetAction Z).obj P, U) →ₗ[Γ(Z.left, U)] stalkObj P.val x,
      (∀ m, g m = moduleGerm P.val U x hx m) ∧
        IsLocalizedModule (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl g := by
  have : ((forgetAction Z).obj P).IsQuasicoherent := hP
  let := TopCat.Presheaf.algebra_section_stalk (U := U) Z.left.presheaf ⟨x, hx⟩
  have : IsLocalization.AtPrime (Z.left.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  let : Module Γ(Z.left, U) (stalkObj P.val x) :=
    Module.compHom _ (Z.left.presheaf.germ U x hx).hom
  let g : Γ((forgetAction Z).obj P, U) →ₗ[Γ(Z.left, U)] stalkObj P.val x :=
    { toFun := fun m => moduleGerm P.val U x hx m
      map_add' := fun m m' => map_add (moduleGerm P.val U x hx) m m'
      map_smul' := fun a m => (germ_smul_moduleGerm P hx a m).symm }
  refine ⟨g, fun _ => rfl, ⟨fun s => ?_, fun a => ?_, fun {t₁ t₂} h => ?_⟩⟩
  · have hu := IsLocalization.map_units (Z.left.presheaf.stalk x) s
    rw [Module.End.isUnit_iff]
    exact ⟨fun a b hab => hu.smul_left_cancel.1 hab, fun b => ⟨hu.unit⁻¹.1 • b,
      show algebraMap Γ(Z.left, U) (Z.left.presheaf.stalk x) s.1 • hu.unit⁻¹.1 • b = b by
        rw [smul_smul, IsUnit.mul_val_inv, one_smul]⟩⟩
  · obtain ⟨⟨t, s⟩, e⟩ :=
      (Scheme.Modules.isLocalizedModule_germLinearMap (M := (forgetAction Z).obj P) hU hx).surj a
    obtain ⟨V, hV, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := P.val) a
    have hVU : x ∈ V ⊓ U := ⟨hV, hx⟩
    let r := restrictSections Z (inf_le_right : V ⊓ U ≤ U) s.1
    let m' := restrictDSection P (inf_le_left : V ⊓ U ≤ V) m
    have em : moduleGerm P.val (V ⊓ U) x hVU m' = moduleGerm P.val V x hV m :=
      DerivedTensor.moduleGerm_res inf_le_left hVU m
    have er : Z.left.presheaf.germ (V ⊓ U) x hVU r = Z.left.presheaf.germ U x hx s.1 :=
      TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE inf_le_right) x hVU s.1
    have h₁ := germ_smul_moduleGerm P hVU r m'
    have h₂ := PresheafOfModules.germ_smul (R := Z.left.presheaf) ((forgetAction Z).obj P).val x
      (V ⊓ U) hVU r m'
    refine ⟨⟨t, s⟩, Eq.trans ?_ e⟩
    rw [← em]
    refine (congrArg (fun q : Z.left.presheaf.stalk x => q •
      (show ↑(TopCat.Presheaf.stalk P.val.presheaf x) from moduleGerm P.val (V ⊓ U) x hVU m'))
      er.symm).trans ((h₁.trans h₂).trans ?_)
    rw [er]
    rfl
  · exact (Scheme.Modules.isLocalizedModule_germLinearMap (M := (forgetAction Z).obj P)
      hU hx).exists_of_eq h

/-- The germs of the tensor products of sections are their localisation at the point. -/
theorem exists_tensorGerm (hP : isQuasicoherentDModule Z P) (hQ : isQuasicoherentDModule Z Q)
    {U : Z.left.Opens} (hU : IsAffineOpen U) {x : Z.left} (hx : x ∈ U) :
    ∃ Φ : Γ((forgetAction Z).obj P, U) ⊗[Γ(Z.left, U)] Γ((forgetAction Z).obj Q, U) →+
        StalkProduct P Q x,
      (∀ w, tensorStalkMap P Q x (Φ w) =
        moduleGerm (tensorOverFunctions P Q).val U x hx (tensorSectionLift P Q U w)) ∧
      (∀ z, ∃ w s, x ∈ Z.left.basicOpen s ∧ Φ w = Z.left.presheaf.germ U x hx s • z) ∧
      ∀ w, Φ w = 0 → ∃ s : Γ(Z.left, U), x ∈ Z.left.basicOpen s ∧ s • w = 0 := by
  let A := Γ(Z.left, U)
  let O := Z.left.presheaf.stalk x
  let := TopCat.Presheaf.algebra_section_stalk (U := U) Z.left.presheaf ⟨x, hx⟩
  let S := (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have : IsLocalization S O := hU.isLocalization_stalk ⟨x, hx⟩
  let : Module A (stalkObj P.val x) := Module.compHom _ (Z.left.presheaf.germ U x hx).hom
  let : Module A (stalkObj Q.val x) := Module.compHom _ (Z.left.presheaf.germ U x hx).hom
  have : IsScalarTower A O (stalkObj P.val x) := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A O (stalkObj Q.val x) := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨g, hg, _⟩ := isLocalizedModule_moduleGerm hP hU hx
  obtain ⟨g', hg', _⟩ := isLocalizedModule_moduleGerm hQ hU hx
  let e : StalkProduct P Q x ≃ₗ[O] stalkObj P.val x ⊗[A] stalkObj Q.val x :=
    IsLocalization.moduleTensorEquiv S O (stalkObj P.val x) (stalkObj Q.val x)
  let Φ : Γ((forgetAction Z).obj P, U) ⊗[A] Γ((forgetAction Z).obj Q, U) →ₗ[A]
      StalkProduct P Q x :=
    (e.symm.toLinearMap.restrictScalars A).comp (TensorProduct.map g g')
  have hΦ : IsLocalizedModule S Φ :=
    IsLocalizedModule.of_linearEquiv S (TensorProduct.map g g') (e.symm.restrictScalars A)
  refine ⟨Φ.toAddMonoidHom, fun w => ?_, fun z => ?_, fun w hw => ?_⟩
  · induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul m n =>
      refine (congrArg (tensorStalkMap P Q x) ?_).trans (tensorStalkMap_germ P Q hx m n)
      refine e.injective ((e.apply_symm_apply _).trans ?_)
      rw [TensorProduct.map_tmul, hg, hg']
      rfl
  · obtain ⟨⟨w, s⟩, hws⟩ := IsLocalizedModule.surj S Φ z
    exact ⟨w, s.1, (Scheme.Modules.notMem_primeIdealOf_iff hU hx s.1).1 s.2, hws.symm⟩
  · obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S Φ (m := w)).1 hw
    exact ⟨s.1, (Scheme.Modules.notMem_primeIdealOf_iff hU hx s.1).1 s.2, hs⟩

variable [CharZero k] [Smooth Z.hom]

theorem bijective_tensorSectionLift_and_isLocalizingOn (hP : isQuasicoherentDModule Z P)
    (hQ : isQuasicoherentDModule Z Q) {U : Z.left.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (tensorSectionLift P Q U) ∧
      ((forgetAction Z).obj (tensorOverFunctions P Q)).IsLocalizingOn U := by
  let F := (forgetAction Z).obj (tensorOverFunctions P Q)
  have surj : ∀ (x : Z.left) (hx : x ∈ U) (V : Z.left.Opens) (hxV : x ∈ V) (hVU : V ≤ U)
      (t : Γ(F, V)), ∃ w s, x ∈ Z.left.basicOpen s ∧
        F.presheaf.germ U x hx (tensorSectionLift P Q U w) =
          F.presheaf.germ V x hxV (Z.left.presheaf.map (homOfLE hVU).op s • t) := by
    intro x hx V hxV hVU t
    obtain ⟨Φ, hΦ, hsurj, -⟩ := exists_tensorGerm hP hQ hU hx
    obtain ⟨z, hz⟩ := (bijective_tensorStalkMap P Q x).2
      (moduleGerm (tensorOverFunctions P Q).val V x hxV t)
    obtain ⟨w, s, hs, hws⟩ := hsurj z
    refine ⟨w, s, hs, (hΦ w).symm.trans ?_⟩
    rw [hws, tensorStalkMap_smul, hz,
      ← TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE hVU) x hxV s]
    exact germ_smul_moduleGerm (tensorOverFunctions P Q) hxV _ t
  have inj : ∀ (x : Z.left) (hx : x ∈ U) w,
      F.presheaf.germ U x hx (tensorSectionLift P Q U w) = 0 →
        ∃ s : Γ(Z.left, U), x ∈ Z.left.basicOpen s ∧ s • w = 0 := by
    intro x hx w hw
    obtain ⟨Φ, hΦ, -, hker⟩ := exists_tensorGerm hP hQ hU hx
    exact hker w ((bijective_tensorStalkMap P Q x).1 (((hΦ w).trans hw).trans (map_zero _).symm))
  exact ⟨Scheme.Modules.bijective_of_stalk_localization hU _ surj inj,
    Scheme.Modules.isLocalizingOn_of_stalk_localization hU _ surj inj⟩

/-- **Sections of a tensor product over the functions on an affine open.** -/
theorem bijective_tensorSectionLift (hP : isQuasicoherentDModule Z P)
    (hQ : isQuasicoherentDModule Z Q) {U : Z.left.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (tensorSectionLift P Q U) :=
  (bijective_tensorSectionLift_and_isLocalizingOn hP hQ hU).1

/-- **The tensor product over the functions of quasi-coherent D-modules is quasi-coherent.** -/
theorem isQuasicoherentDModule_tensor (hP : isQuasicoherentDModule Z P)
    (hQ : isQuasicoherentDModule Z Q) :
    isQuasicoherentDModule Z (tensorOverFunctions P Q) :=
  Scheme.Modules.isQuasicoherent_of_isLocalizingOn _ (fun U : Z.left.affineOpens => U.1)
    (fun U => U.2) (iSup_affineOpens_eq_top Z.left)
    fun U => (bijective_tensorSectionLift_and_isLocalizingOn hP hQ U.2).2

end Tensor

end LanglandsSatake

end
