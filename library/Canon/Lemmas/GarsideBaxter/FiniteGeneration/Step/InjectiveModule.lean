/-
Injective modules over a finite-dimensional Hopf algebra.
-/
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.RingTheory.ExtAlgebra.InternalHom
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Module.Injective

/-!
# Injective modules over a finite-dimensional Hopf algebra

A finite-dimensional Hopf algebra `K` over a field is self-injective, by its Frobenius form, and
a left integral embeds every module `X` into the projective module `K ⊗ X`.  Hence a
finite-dimensional projective module is injective, and a finite-dimensional module into which all
`Ext` groups of large degree from finite-dimensional modules vanish is injective.

## Main results

* `GarsideBaxter.FiniteGeneration.injective_of_projective`.
* `GarsideBaxter.FiniteGeneration.injective_of_forall_ext_eq_zero`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits Bialgebra
open Coalgebra (counit comul)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k K : Type u} [Field k] [Ring K]

section Bialgebra

variable [Bialgebra k K]

variable (k) in
/-- The tensor product of modules as a vector space. -/
def tensorObjEquiv (N M : ModuleCat.{u} K) : tensorObj k N M ≃ₗ[k] N ⊗[k] M where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x :=
    LinearMap.congr_fun (tensorRep_algebraMap (k := k) N M r) (show N ⊗[k] M from x)

/-- The tensor product of finite-dimensional modules is finite-dimensional. -/
instance finiteDimensional_tensorObj (N M : ModuleCat.{u} K) [FiniteDimensional k N]
    [FiniteDimensional k M] : FiniteDimensional k (tensorObj k N M) :=
  (tensorObjEquiv k N M).symm.finiteDimensional

end Bialgebra

variable [HopfAlgebra k K] [FiniteDimensional k K]

/-- A finite-dimensional Hopf algebra over a field is self-injective. -/
theorem baer_self (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K] [FiniteDimensional k K] :
    Module.Baer K K := by
  intro J f
  obtain ⟨φ, h0, hφ⟩ := Hopf.exists_rightIntegralOn_ne_zero (k := k) (H := K)
  have hbij := Hopf.mulRight_apply_bijective h0 hφ
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := J.restrictScalars k)
    (φ ∘ₗ (f.restrictScalars k : J →ₗ[k] K))
  obtain ⟨a, ha⟩ := hbij.2 l
  refine ⟨LinearMap.toSpanSingleton K K a, fun x hx => hbij.1 (LinearMap.ext fun y => ?_)⟩
  have h := LinearMap.congr_fun hl ⟨y * x, J.mul_mem_left y hx⟩
  have hf : f ⟨y * x, J.mul_mem_left y hx⟩ = y * f ⟨x, hx⟩ := f.map_smul y ⟨x, hx⟩
  simp [← ha, mul_assoc] at h
  simpa [LinearMap.toSpanSingleton_apply] using h.trans (congrArg φ hf)

/-- A finitely generated module is finite-dimensional. -/
theorem finiteDimensional_of_finite (k : Type u) {K : Type u} [Field k] [Ring K] [Algebra k K]
    [FiniteDimensional k K] (V : ModuleCat.{u} K) [Module.Finite K V] : FiniteDimensional k V :=
  Module.Finite.trans K V

variable (k) in
/-- **A finite-dimensional projective module is injective.** -/
theorem injective_of_projective (P : ModuleCat.{u} K) [FiniteDimensional k P] [Projective P] :
    Injective P := by
  have : Module.Projective K P := (IsProjective.iff_projective P).2 inferInstance
  have : Module.Finite K P := Module.Finite.of_restrictScalars_finite k K P
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' K P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hP : Module.Baer K P := fun J f => by
    choose g hg using fun i => baer_self k K J ((LinearMap.proj i ∘ₗ s) ∘ₗ f)
    refine ⟨π ∘ₗ LinearMap.pi g, fun x hx => ?_⟩
    have h : LinearMap.pi g x = s (f ⟨x, hx⟩) := funext fun i => hg i x hx
    rw [LinearMap.comp_apply, h]
    exact LinearMap.congr_fun hs _
  have : Module.Injective K P := hP.injective
  exact Module.injective_object_of_injective_module K P

variable (k) in
/-- Every finite-dimensional module is a submodule of a finite-dimensional projective one. -/
theorem exists_mono_projective (X : ModuleCat.{u} K) [FiniteDimensional k X] :
    ∃ (I : ModuleCat.{u} K) (f : X ⟶ I), FiniteDimensional k I ∧ Projective I ∧ Mono f := by
  obtain ⟨Λ, hΛ, hint⟩ := Hopf.exists_leftIntegral_ne_zero (k := k) (H := K)
  let i : trivialModule k K ⟶ ModuleCat.of K K :=
    ModuleCat.ofHom (X := trivialModule k K) (Y := K)
      { toFun := fun c => trivialModuleEquiv k K c • Λ
        map_add' := fun c c' => by simp [add_smul]
        map_smul' := fun a c => by
          show trivialModuleEquiv k K (a • c) • Λ = a • (trivialModuleEquiv k K c • Λ)
          rw [trivialModuleEquiv_smul, smul_eq_mul, mul_smul_comm, hint, smul_smul, mul_comm] }
  have : Mono i := (ModuleCat.mono_iff_injective i).2 fun c c' h =>
    (trivialModuleEquiv k K).injective (smul_left_injective k hΛ h)
  have : Module.Finite K (ModuleCat.of K K) := inferInstanceAs (Module.Finite K K)
  have := finiteDimensional_of_finite k (ModuleCat.of K K)
  have : Projective (ModuleCat.of K K) := (IsProjective.iff_projective _).1 inferInstance
  refine ⟨(tensorRightFunctor k X).obj (ModuleCat.of K K),
    (trivialTensorIso k X).inv ≫ (tensorRightFunctor k X).map i,
    finiteDimensional_tensorObj _ _, projective_tensorRightFunctor_obj _ _, inferInstance⟩

/-- **A module of finite injective dimension is injective**: it suffices that all classes of
large degree from finite-dimensional modules vanish. -/
theorem injective_of_forall_ext_eq_zero (M : ModuleCat.{u} K) (N : ℕ)
    (h : ∀ n, N ≤ n → ∀ X : ModuleCat.{u} K, FiniteDimensional k X → ∀ x : Ext X M n, x = 0) :
    Injective M := by
  have step : ∀ n, 1 ≤ n →
      (∀ X : ModuleCat.{u} K, FiniteDimensional k X → ∀ x : Ext X M (n + 1), x = 0) →
      ∀ X : ModuleCat.{u} K, FiniteDimensional k X → ∀ x : Ext X M n, x = 0 := by
    intro n hn hsucc X hX x
    obtain ⟨I, f, hI, hP, hf⟩ := exists_mono_projective k X
    let S : ShortComplex (ModuleCat.{u} K) :=
      ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
        mono_f := hf
        epi_g := inferInstanceAs (Epi (cokernel.π f)) }
    have hfin : FiniteDimensional k S.X₃ := Module.Finite.of_surjective
      (S.g.hom.restrictScalars k) ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g)
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS M x (add_comm 1 n)
      (hsucc _ hfin _)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    rw [← hy, show y = 0 from Ext.eq_zero_of_projective y, Ext.comp_zero]
  have main : ∀ d n, 1 ≤ n → N ≤ n + d →
      ∀ X : ModuleCat.{u} K, FiniteDimensional k X → ∀ x : Ext X M n, x = 0 := by
    intro d
    induction d with
    | zero => exact fun n _ hn => h n (by simpa using hn)
    | succ d ih => exact fun n h1 hn => step n h1 (ih (n + 1) (by lia) (by lia))
  have hB : Module.Baer K M := fun J f => by
    let S : ShortComplex (ModuleCat.{u} K) := ShortComplex.mk
      (ModuleCat.ofHom (X := J) (Y := K) J.subtype) (ModuleCat.ofHom (X := K) J.mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero J).2 x.2))
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2
        (LinearMap.exact_subtype_mkQ J))
      ((ModuleCat.mono_iff_injective _).2 J.subtype_injective)
      ((ModuleCat.epi_iff_surjective _).2 J.mkQ_surjective)
    have : Module.Finite K S.X₃ := inferInstanceAs (Module.Finite K (K ⧸ J))
    have hfin := finiteDimensional_of_finite k S.X₃
    obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ (ModuleCat.ofHom f))
      (add_zero 1) (main N 1 le_rfl (by lia) _ hfin _)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 g
    rw [Ext.mk₀_comp_mk₀] at hg
    have hg' := (Ext.mk₀_bijective _ _).1 hg
    exact ⟨g.hom, fun x hx => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg') ⟨x, hx⟩⟩
  have : Module.Injective K M := hB.injective
  exact Module.injective_object_of_injective_module K M

end GarsideBaxter.FiniteGeneration
