import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Affine
import Canon.Lemmas.LanglandsStatement.Semipurity.FreeOnOpen
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Modules over an algebra sheaf on a scheme: acyclicity on open sets

Let `φ : O_X ⟶ D` be a map of sheaves of rings, for instance differential operators. If the
`O_X`-module under a sheaf `N` of left `D`-modules is acyclic on `U`, then `Ext^q(D|_U, N)` vanishes
for `q > 0`: injective `D`-modules are flasque, so dimension shifting applies. In particular this
holds for `U` affine and `N` quasi-coherent over `O_X`.

## Main results

* `Semipurity.subsingleton_ext_freeOn_of_isAcyclicOn`: the vanishing.
* `Semipurity.subsingleton_ext_freeOn_of_isAffineOpen`: the affine quasi-coherent case.
-/

universe w u

open CategoryTheory Limits Abelian Opposite

namespace Semipurity

open AlgebraicGeometry

variable {X : Scheme.{u}} {D : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (φ : X.ringCatSheaf ⟶ D)

/-- The `O_X`-module under a `D`-module. -/
noncomputable abbrev underlyingModule : SheafOfModules.{u} D ⥤ X.Modules :=
  SheafOfModules.restrictScalars.{u} φ

instance underlyingModule_additive : (underlyingModule φ).Additive :=
  ⟨rfl⟩

/-- A short exact sequence of `D`-modules is one of `O_X`-modules. -/
theorem shortExact_restrictScalars {S : ShortComplex (SheafOfModules.{u} D)} (hS : S.ShortExact) :
    (S.map (underlyingModule φ)).ShortExact := by
  have hab : ((S.map (underlyingModule φ)).map
      (Scheme.Modules.toAbSheaf (X := X))).ShortExact := by
    have := hS.mono_f
    have := hS.epi_g
    change (S.map (SheafOfModules.toSheaf.{u} D)).ShortExact
    exact
      { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
        mono_f := inferInstanceAs (Mono ((SheafOfModules.toSheaf.{u} D).map S.f))
        epi_g := Scheme.Modules.epi_toSheaf_map D S.g (hg := hS.epi_g) }
  have : (Scheme.Modules.toAbSheaf (X := X)).Faithful :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Faithful
  exact
    { exact := (Scheme.Modules.toAbSheaf (X := X)).reflects_exact_of_faithful _ hab.exact
      mono_f := (Scheme.Modules.toAbSheaf (X := X)).mono_of_mono_map hab.mono_f
      epi_g := (Scheme.Modules.toAbSheaf (X := X)).epi_of_epi_map hab.epi_g }

variable [HasExt.{w} (SheafOfModules.{u} D)]

/-- If the underlying `O_X`-module is acyclic on `U`, the module has no higher extensions by the
free module on `U`. -/
theorem subsingleton_ext_freeOn_of_isAcyclicOn (U : X.Opens) :
    ∀ (n : ℕ) (N : SheafOfModules.{u} D),
      Scheme.Modules.IsAcyclicOn ((underlyingModule φ).obj N) U →
      Subsingleton (Ext.{w} (SheafOfModules.freeOn D U) N (n + 1)) := by
  have := SheafOfModules.isGrothendieckAbelian D
  have hflasque : ∀ N : SheafOfModules.{u} D,
      Scheme.Modules.IsFlasque ((underlyingModule φ).obj (Injective.under N)) :=
    fun N _ _ h => Scheme.Modules.surjective_map_of_injective (Injective.under N) (homOfLE h)
  intro n
  induction n with
  | zero =>
    intro N hN
    refine subsingleton_of_forall_eq 0 fun α => ?_
    have hS : (ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS α (Ext.eq_zero_of_injective _) (zero_add 1)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
    obtain ⟨t, ht⟩ := Scheme.Modules.app_surjective_of_openCohomology_eq_zero
      (shortExact_restrictScalars φ hS) (fun a => hN 0 a)
      (SheafOfModules.freeOnEquiv (R := D) U S.X₃ f)
    let g : SheafOfModules.freeOn D U ⟶ S.X₂ := (SheafOfModules.freeOnEquiv (R := D) U S.X₂).symm t
    have hf : g ≫ S.g = f := (SheafOfModules.freeOnEquiv (R := D) U S.X₃).injective <| by
      rw [SheafOfModules.freeOnEquiv_comp]
      erw [AddEquiv.apply_symm_apply]
      exact ht
    rw [← hf, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega), hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro N hN
    refine subsingleton_of_forall_eq 0 fun α => ?_
    have hS : (ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS α (Ext.eq_zero_of_injective _) rfl
    have := ih _ (Scheme.Modules.isAcyclicOn_of_shortExact (shortExact_restrictScalars φ hS) hN
      ((hflasque N).isAcyclicOn U))
    rw [Subsingleton.elim β 0, Ext.zero_comp]

/-- A module quasi-coherent over `O_X` has no higher extensions by the free module on an affine
open. -/
theorem subsingleton_ext_freeOn_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U)
    (N : SheafOfModules.{u} D)
    (hN : ((underlyingModule φ).obj N).IsQuasicoherent) (n : ℕ) :
    Subsingleton (Ext.{w} (SheafOfModules.freeOn D U) N (n + 1)) :=
  subsingleton_ext_freeOn_of_isAcyclicOn φ U n N
    (@Scheme.Modules.isAcyclicOn_of_isAffineOpen _ _ hN _ hU)

end Semipurity
