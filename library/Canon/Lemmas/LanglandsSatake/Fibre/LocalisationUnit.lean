/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.LanglandsSatake.Fibre.CutClass

/-!
# Modules local at a function and modules killed by its powers

The unit `K → K[1/s]` is invertible when `s` acts bijectively on the stalks of `K`, as on a
localisation, and `K[1/s]` vanishes when every germ is killed by a power of `s`, as for a
quasi-coherent module that is zero where `s` is invertible. The cut sequence
`0 → K → K[1/s] → K ⊗ (O[1/s]/O) → 0` is short exact when the unit is injective.

## Main results

* `LanglandsSatake.isIso_localisationUnit_localisation`
* `LanglandsSatake.isZero_localisation_of_isZeroOn`
* `LanglandsSatake.shortExact_cutSequence`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules
open scoped TensorProduct

open ClassicalLanglands.DerivedTensor (moduleGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

/-- Tensoring with a localisation does nothing to a module where the denominators are bijective. -/
theorem bijective_tmul_localized {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] (S : Submonoid R) (f : R →ₗ[R] L) [IsLocalizedModule S f]
    (hM : ∀ c ∈ S, Function.Bijective fun m : M => c • m) :
    Function.Bijective fun m : M => m ⊗ₜ[R] f 1 := by
  have hu : ∀ c : S, IsUnit (algebraMap R (Module.End R (M →ₗ[R] M)) c) := fun c => by
    obtain ⟨v, hv⟩ := (Module.End.isUnit_iff (algebraMap R (Module.End R M) c)).2 (hM c c.2)
    refine (Module.End.isUnit_iff _).2 ⟨fun φ ψ h => LinearMap.ext fun m =>
      (hM c c.2).1 (LinearMap.congr_fun h m), fun φ => ⟨v.inv ∘ₗ φ, LinearMap.ext fun m => ?_⟩⟩
    change algebraMap R (Module.End R M) c (v.inv (φ m)) = φ m
    rw [← hv, ← Module.End.mul_apply, v.val_inv, Module.End.one_apply]
  let g : L →ₗ[R] M →ₗ[R] M := IsLocalizedModule.lift S f (LinearMap.lsmul R M) hu
  refine ⟨Function.LeftInverse.injective (g := TensorProduct.lift g.flip) fun m => ?_,
    fun t => ?_⟩
  · rw [TensorProduct.lift.tmul, LinearMap.flip_apply, ← LinearMap.comp_apply g f,
      IsLocalizedModule.lift_comp, LinearMap.lsmul_apply, one_smul]
  · induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.zero_tmul _ _⟩
    | add a b ha hb =>
      obtain ⟨m, rfl⟩ := ha
      obtain ⟨n, rfl⟩ := hb
      exact ⟨m + n, TensorProduct.add_tmul _ _ _⟩
    | tmul m y =>
      obtain ⟨⟨r, c⟩, hy⟩ := IsLocalizedModule.surj S f y
      obtain ⟨m', rfl⟩ := (hM c c.2).2 m
      refine ⟨r • m', ?_⟩
      change (r • m') ⊗ₜ[R] f 1 = ((c : R) • m') ⊗ₜ[R] y
      rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← f.map_smul, smul_eq_mul, mul_one]
      exact congrArg _ hy.symm

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (s : Γ(X.left, ⊤)) {K : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The stalks of the tensor product are linear over the functions. -/
theorem map_smul_tensorStalkEquiv (M N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (x : X.left) (r : X.left.presheaf.stalk x)
    (t : StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x) :
    tensorStalkEquiv M N x (r • t) =
      r • (show StalkModule X (((tensorFunctor X).obj M).obj N) x from
        tensorStalkEquiv M N x t) :=
  tensorStalkMap_smul M N x r t

/-- The unit on stalks. -/
theorem stalkAb_map_localisationUnit (x : X.left) (t : StalkModule X K x) :
    (stalkAb (differentialOperatorSheaf X) x).map (X := K) ((localisationUnit s).app K) t =
      tensorStalkEquiv K (localFunctions s) x (t ⊗ₜ
        ((stalkFunctionMap (localFunctionsUnit s) x) ∘ₗ (stalkStructureEquiv X x).toLinearMap)
          1) := by
  change (stalkAb (differentialOperatorSheaf X) x).map
    (tensorFunctorUnitHom K ≫ ((tensorFunctor X).obj K).map (localFunctionsUnit s)) t = _
  rw [Functor.map_comp]
  refine (congrArg _ (stalkAb_map_tensorFunctorUnit K x t)).trans ?_
  refine (tensorStalkEquiv_map_right K (localFunctionsUnit s) x _).trans ?_
  change tensorStalkEquiv K (localFunctions s) x
    (t ⊗ₜ stalkLinearMap (localFunctionsUnit s) x (stalkOne X x)) = _
  exact congrArg (fun y => tensorStalkEquiv K (localFunctions s) x (t ⊗ₜ
    stalkLinearMap (localFunctionsUnit s) x y)) (one_smul (X.left.presheaf.stalk x) _).symm

/-- The unit is bijective on the stalks where `s` acts bijectively. -/
theorem bijective_stalkAb_map_localisationUnit
    (h : ∀ x, Function.Bijective fun t : StalkModule X K x => cutGerm s x • t) (x : X.left) :
    Function.Bijective fun t : StalkModule X K x =>
      (stalkAb (differentialOperatorSheaf X) x).map (X := K) ((localisationUnit s).app K) t := by
  have := isLocalizedModule_stalk_localFunctions s x
  rw [show (fun t : StalkModule X K x =>
    (stalkAb (differentialOperatorSheaf X) x).map (X := K) ((localisationUnit s).app K) t) = _ from
    funext (stalkAb_map_localisationUnit s x)]
  refine (tensorStalkEquiv K (localFunctions s) x).bijective.comp (bijective_tmul_localized
    (M := StalkModule X K x) (Submonoid.powers (cutGerm s x)) _ fun c hc => ?_)
  obtain ⟨n, rfl⟩ := hc
  induction n with
  | zero =>
    simp only [pow_zero, one_smul]
    exact Function.bijective_id
  | succ n ih => simpa only [pow_succ, mul_smul, Function.comp_def] using ih.comp (h x)

/-- **The unit is invertible where `s` acts bijectively on the stalks.** -/
theorem isIso_localisationUnit
    (h : ∀ x, Function.Bijective fun t : StalkModule X K x => cutGerm s x • t) :
    IsIso ((localisationUnit s).app K) :=
  isIso_of_stalkAb _ fun x => (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_stalkAb_map_localisationUnit s h x)

/-- The stalks of a tensor product are linear over those of the functions for `s`. -/
theorem bijective_cutGerm_smul_localisation (x : X.left) :
    Function.Bijective fun t : StalkModule X ((localisation s).obj K) x => cutGerm s x • t := by
  have := isLocalizedModule_stalk_localFunctions s x
  let f := (stalkFunctionMap (localFunctionsUnit s) x) ∘ₗ (stalkStructureEquiv X x).toLinearMap
  obtain ⟨v, hv⟩ := IsLocalizedModule.map_units f
    (⟨cutGerm s x, 1, pow_one _⟩ : Submonoid.powers (cutGerm s x))
  let e := tensorStalkEquiv K (localFunctions s) x
  have hs : ∀ w : StalkModule X K x ⊗[X.left.presheaf.stalk x] StalkModule X (localFunctions s) x,
      cutGerm s x • (show StalkModule X ((localisation s).obj K) x from e w) =
        e (cutGerm s x • w) := fun w =>
    (map_smul_tensorStalkEquiv K (localFunctions s) x (cutGerm s x) w).symm
  have hb : Function.Bijective (v.val.lTensor (StalkModule X K x)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨v.inv.lTensor _, fun w => ?_, fun w => ?_⟩ <;>
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← Module.End.mul_eq_comp]
    · rw [v.inv_val, Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.id_apply]
    · rw [v.val_inv, Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.id_apply]
  have hsm : ∀ w, v.val.lTensor (StalkModule X K x) w = cutGerm s x • w := fun w => by
    rw [hv]
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero]
    | add a b ha hb => rw [map_add, ha, hb, smul_add]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, Module.algebraMap_end_apply, TensorProduct.tmul_smul]
  exact (Function.Bijective.of_comp_iff _ e.bijective).1
    (Eq.mpr (congrArg Function.Bijective (funext fun w => (hs w).trans (congrArg e (hsm w).symm)))
      (e.bijective.comp hb))

/-- **The unit is invertible at localisations.** -/
theorem isIso_localisationUnit_localisation :
    IsIso ((localisationUnit s).app ((localisation s).obj K)) :=
  isIso_localisationUnit s fun x => bijective_cutGerm_smul_localisation s x

/-- A module whose germs are killed by powers of `s` has no localisation. -/
theorem isZero_localisation
    (h : ∀ x (t : StalkModule X K x), ∃ n : ℕ, cutGerm s x ^ n • t = 0) :
    IsZero ((localisation s).obj K) := by
  refine isZero_of_stalkAb _ fun x => ?_
  have := isLocalizedModule_stalk_localFunctions s x
  let f := (stalkFunctionMap (localFunctionsUnit s) x) ∘ₗ (stalkStructureEquiv X x).toLinearMap
  have : Subsingleton
      (StalkModule X K x ⊗[X.left.presheaf.stalk x] StalkModule X (localFunctions s) x) :=
    subsingleton_of_forall_eq 0 fun w => by
      induction w using TensorProduct.induction_on with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul a b =>
        obtain ⟨n, hn⟩ := h x a
        obtain ⟨b', rfl⟩ := ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f
          (⟨cutGerm s x ^ n, n, rfl⟩ : Submonoid.powers (cutGerm s x)))).2 b
        refine Eq.trans (TensorProduct.tmul_smul (cutGerm s x ^ n) a b') ?_
        rw [TensorProduct.smul_tmul', hn, TensorProduct.zero_tmul]
  have : Subsingleton ↑((stalkAb (differentialOperatorSheaf X) x).obj ((localisation s).obj K)) :=
    (tensorStalkEquiv K (localFunctions s) x).toEquiv.symm.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- **A quasi-coherent module zero where `s` is invertible has no localisation.** -/
theorem isZero_localisation_of_isZeroOn (hK : isQuasicoherentDModule X K)
    (h : IsZeroOn K (X.left.basicOpen s)) : IsZero ((localisation s).obj K) := by
  refine isZero_localisation s fun x t => ?_
  obtain ⟨U, hU, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := K.val) t
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hU
  let g := restrictSections X (le_top : W ≤ ⊤) s
  have hg : X.left.basicOpen g ≤ X.left.basicOpen s :=
    (X.left.basicOpen_res s (homOfLE (le_top : W ≤ ⊤)).op).trans_le inf_le_right
  let m' : sectionsModule X K W := restrictModule X K hle m
  obtain ⟨j, hj⟩ := exists_pow_smul_eq_zero hK hW g m' ((h _ hg).elim _ _)
  refine ⟨j, ?_⟩
  have e : DerivedTensor.moduleGerm K.val W x hxW m' = DerivedTensor.moduleGerm K.val U x hU m :=
    DerivedTensor.moduleGerm_res hle hxW m
  rw [← e, cutGerm, ← TopCat.Presheaf.germ_res_apply X.left.presheaf
    (homOfLE (le_top : W ≤ ⊤)) x hxW s, ← map_pow]
  refine (germ_smul_moduleGerm K hxW _ m').trans ?_
  exact (congrArg (DerivedTensor.moduleGerm K.val W x hxW) hj).trans (map_zero _)

/-- **The cut sequence is short exact where the unit is injective.** -/
theorem shortExact_cutSequence [Mono ((localisationUnit s).app K)] :
    (ShortComplex.mk ((localisationUnit s).app K) ((cutProjection s).app K)
      (localisationUnit_comp_cutQuotient s K)).ShortExact := by
  let S₀ : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    ShortComplex.mk (localFunctionsUnit s) (cutQuotient s) (cokernel.condition _)
  have h₀ : S₀.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  have : Epi (cutQuotient s) := inferInstanceAs (Epi (cokernel.π _))
  refine (shortExact_iff_stalkAb _).2 fun x => ?_
  have hsurj : Function.Surjective (stalkLinearMap (cutQuotient s) x) :=
    (AddCommGrpCat.epi_iff_surjective _).1
      ((stalkAb (differentialOperatorSheaf X) x).map_epi (cutQuotient s))
  have hex : Function.Exact (stalkLinearMap (localFunctionsUnit s) x)
      (stalkLinearMap (cutQuotient s) x) :=
    (ShortComplex.ab_exact_iff_function_exact _).1 (h₀.map (stalkAb _ x))
  let c := stalkStructureEquiv X x
  let f := (stalkFunctionMap (localFunctionsUnit s) x) ∘ₗ c.toLinearMap
  let g := ((TensorProduct.mk (X.left.presheaf.stalk x) (StalkModule X K x) _).flip (f 1))
  have hg : g = (stalkLinearMap (localFunctionsUnit s) x).lTensor _ ∘ₗ
      (TensorProduct.congr (LinearEquiv.refl _ _) c).toLinearMap ∘ₗ
        (TensorProduct.rid _ _).symm.toLinearMap := LinearMap.ext fun _ => rfl
  refine shortExact_of_addEquiv (AddEquiv.refl (StalkModule X K x))
    (tensorStalkEquiv K (localFunctions s) x) (tensorStalkEquiv K _ x) (f := g.toAddMonoidHom)
    (g := ((stalkLinearMap (cutQuotient s) x).lTensor _).toAddMonoidHom)
    (stalkAb_map_localisationUnit s x) (tensorStalkEquiv_map_right K (cutQuotient s) x) ?_ ?_
    (LinearMap.lTensor_surjective _ hsurj)
  · refine fun a b hab => (AddCommGrpCat.mono_iff_injective
      ((stalkAb (differentialOperatorSheaf X) x).map ((localisationUnit s).app K))).1
      inferInstance ?_
    exact (stalkAb_map_localisationUnit s x a).trans
      ((congrArg _ hab).trans (stalkAb_map_localisationUnit s x b).symm)
  · rw [LinearMap.toAddMonoidHom_coe, hg]
    refine fun y => (lTensor_exact _ hex hsurj y).trans ⟨fun ⟨w, hw⟩ => ?_,
      fun ⟨a, ha⟩ =>
        ⟨TensorProduct.congr (LinearEquiv.refl _ _) c ((TensorProduct.rid _ _).symm a), ha⟩⟩
    obtain ⟨a, rfl⟩ := ((TensorProduct.rid _ _).symm.trans
      (TensorProduct.congr (LinearEquiv.refl _ _) c)).surjective w
    exact ⟨a, hw⟩

end LanglandsSatake

end
