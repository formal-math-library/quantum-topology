import Canon.Lemmas.ClassicalLanglands.DModule.AffineModule
import Canon.Lemmas.ClassicalLanglands.DModule.OpenDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleHolonomicChart
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsBimodule
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionQuasicoherent

/-!
# Modules determined on an affine open

A sheaf of D-modules whose sections are those over the traces on an affine open `U` is the same
as a module over the operators on `U`: every linear map of sections on `U` extends uniquely to a
map of sheaves, and every finitely presented module occurs as the sections of a quasi-coherent
one.

## Main results

* `LanglandsSatake.exists_hom_app_eq_of_determined`, `LanglandsSatake.hom_ext_of_determined`.
* `LanglandsSatake.bijective_restriction_extendFromOpen`: extensions from `U` are determined.
* `LanglandsSatake.isQuasicoherentDModule_extendFromOpen_of_quasiCompact`: they are
  quasi-coherent.
* `LanglandsSatake.exists_determined_linearEquiv`: finitely presented modules.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  TopologicalSpace

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra operatorsRing Abelian.hasFiniteBiproducts
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}

/-- Extensions from an open are determined there. -/
theorem bijective_restriction_extendFromOpen {X : AlgebraicGeometry.Scheme.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {M : SheafOfModules.{u} R}
    (D V : X.Opens) : Function.Bijective
      (((extendFromOpen D R).obj M).val.map (homOfLE (inf_le_left : V ⊓ D ≤ V)).op) := by
  have hle : D ⊓ V ≤ D ⊓ (V ⊓ D) := le_inf inf_le_left (le_inf inf_le_right inf_le_left)
  have h1 : ∀ {V₁ V₂ : X.Opens} (h : V₁ ≤ V₂) (h' : V₂ ≤ V₁) (z : M.val.obj (op V₂)),
      resHom M h' (resHom M h z) = z := fun h h' z =>
    (resHom_resHom M h' h z).trans ((ConcreteCategory.congr_hom (congrArg M.val.presheaf.map
      (Subsingleton.elim _ (𝟙 (op _)))) z).trans
        (ConcreteCategory.congr_hom (M.val.presheaf.map_id _) z))
  exact ⟨fun a b hab => (h1 (inf_le_inf_left D inf_le_left) hle a).symm.trans
      ((congrArg (resHom M hle) hab).trans (h1 (inf_le_inf_left D inf_le_left) hle b)),
    fun y => ⟨resHom M hle y, h1 hle (inf_le_inf_left D inf_le_left) y⟩⟩

omit [CharZero k] in
/-- The extension of a quasi-coherent D-module from a quasi-compact open is quasi-coherent. -/
theorem isQuasicoherentDModule_extendFromOpen_of_quasiCompact (W : X.left.Opens) [QuasiCompact W.ι]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) :
    isQuasicoherentDModule X ((extendFromOpen W (differentialOperatorSheaf X)).obj M) :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
    (toModulesExtendIso (structureToDifferentialOperatorSheaf X) W M).symm
    (Scheme.Modules.isQuasicoherent_extendOpen W ((forgetAction X).obj M))

omit [CharZero k] in
/-- An affine open of a separated scheme has quasi-compact inclusion. -/
theorem quasiCompact_ι_of_isAffineOpen [X.left.IsSeparated] (hU : IsAffineOpen U) :
    QuasiCompact U.ι := by
  have : IsAffine U := hU
  have : IsAffineHom U.ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) U.ι (terminal.from X.left) inferInstance inferInstance
  infer_instance

variable [Smooth X.hom]

/-- A linear map of sections on an affine open extends to a map into a module determined there. -/
theorem exists_hom_app_eq_of_determined (hU : IsAffineOpen U)
    (hM : isQuasicoherentDModule X M)
    (hN : ∀ V : X.left.Opens,
      Function.Bijective (N.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    (φ : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X N U) :
    ∃ f : M ⟶ N, ∀ m, dSectionsMap f U m = φ m := by
  obtain ⟨s, hs⟩ := exists_overApp_eq hU hM φ
  obtain ⟨f, rfl⟩ := SheafOfModules.exists_over_map_eq hN s
  exact ⟨f, hs⟩

omit [CharZero k] [Smooth X.hom] in
/-- Maps into a module determined on an affine open are told by the sections there. -/
theorem hom_ext_of_determined [CharZero k] [Smooth X.hom] (hU : IsAffineOpen U)
    (hM : isQuasicoherentDModule X M)
    (hN : ∀ V : X.left.Opens,
      Function.Bijective (N.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    {f g : M ⟶ N} (h : ∀ m, dSectionsMap f U m = dSectionsMap g U m) : f = g :=
  (SheafOfModules.bijective_overFunctor_map hN).1 (hom_over_ext hU hM h)

/-- **Finitely presented modules over the operators on an affine open** are the sections of
quasi-coherent modules determined there. -/
theorem exists_determined_linearEquiv [IsSeparated X.hom] (hU : IsAffineOpen U) (P : Type u)
    [AddCommGroup P] [Module (differentialOperatorsOn X U) P]
    [Module.FinitePresentation (differentialOperatorsOn X U) P] :
    ∃ L : SheafOfModules.{u} (differentialOperatorSheaf X), isQuasicoherentDModule X L ∧
      (∀ V : X.left.Opens, Function.Bijective (L.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)) ∧
      Nonempty (P ≃ₗ[differentialOperatorsOn X U] sectionsModule X L U) := by
  have : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  obtain ⟨n, m, b, a, hb, hab⟩ :=
    Module.FinitePresentation.exists_fin' (differentialOperatorsOn X U) P
  have := quasiCompact_ι_of_isAffineOpen hU
  let E := extendFromOpen U (differentialOperatorSheaf X)
  let F := E.obj (freeModule X n)
  have hF : isQuasicoherentDModule X F :=
    isQuasicoherentDModule_extendFromOpen_of_quasiCompact U (isQuasicoherentDModule_freeModule n)
  let u : sectionsModule X (freeModule X n) U ≃ₗ[differentialOperatorsOn X U]
      sectionsModule X F U := LinearEquiv.ofBijective _ (bijective_extendFromOpenUnit_app le_rfl)
  let eₙ := (freeSections X n U).trans u
  let eₘ := freeSections X m U
  obtain ⟨ψ, hψ⟩ := exists_hom_app_eq_of_determined hU (isQuasicoherentDModule_freeModule m)
    (fun V => bijective_restriction_extendFromOpen U V)
    (eₙ.toLinearMap ∘ₗ a ∘ₗ eₘ.symm.toLinearMap : _ →ₗ[_] sectionsModule X F U)
  have hL : isQuasicoherentDModule X (cokernel ψ) :=
    isQuasicoherentDModule_cokernel ψ (isQuasicoherentDModule_freeModule m) hF
  let q := dSectionsMap (cokernel.π ψ) U ∘ₗ eₙ.toLinearMap
  have hq : Function.Surjective q :=
    (app_surjective_of_epi hU (cokernel.π ψ) hF hL).comp eₙ.surjective
  have hker : LinearMap.ker q = LinearMap.range a := by
    ext c
    refine (app_cokernel_π_eq_zero_iff hU ψ (isQuasicoherentDModule_freeModule m) hF
      (eₙ c)).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact ⟨eₘ.symm y, eₙ.injective ((hψ y).symm.trans hy)⟩
    · rintro ⟨d, rfl⟩
      exact ⟨eₘ d, (hψ _).trans (congrArg (fun z => eₙ (a z)) (eₘ.symm_apply_apply d))⟩
  exact ⟨E.obj (cokernel ψ), isQuasicoherentDModule_extendFromOpen_of_quasiCompact U hL,
    fun V => bijective_restriction_extendFromOpen U V,
    ⟨(b.quotKerEquivOfSurjective hb).symm ≪≫ₗ Submodule.quotEquivOfEq _ _
      (hab.linearMap_ker_eq.trans hker.symm) ≪≫ₗ q.quotKerEquivOfSurjective hq ≪≫ₗ
        LinearEquiv.ofBijective _ (bijective_extendFromOpenUnit_app le_rfl)⟩⟩

end LanglandsSatake

end
