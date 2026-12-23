/-
Kernel modules under restriction to a Hopf algebra mapping in.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.ClassKernel
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Comap

/-!
# Restriction of kernel modules

Along a map `j : K → H` of Hopf algebras under which projective modules restrict to projective
ones, a kernel module of a class restricts to a kernel module of the pulled back class, and
restriction commutes with the tensor product.

## Main results

* `GarsideBaxter.FiniteGeneration.restrictTensorIso`.
* `GarsideBaxter.FiniteGeneration.IsClassKernel.comap`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits Bialgebra
open Coalgebra (comul)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]
  (j : K →ₐc[k] H)

/-- A restricted module as a vector space. -/
def restrictEquiv (M : ModuleCat.{u} H) :
    (ModuleCat.restrictScalars (ringHomOf j)).obj M ≃ₗ[k] M where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := congrArg (fun h : H => h • (show M from x)) ((j : K →ₐ[k] H).commutes r)

/-- The restriction of a finite-dimensional module is finite-dimensional. -/
instance finiteDimensional_restrict (M : ModuleCat.{u} H) [FiniteDimensional k M] :
    FiniteDimensional k ((ModuleCat.restrictScalars (ringHomOf j)).obj M) :=
  (restrictEquiv j M).symm.finiteDimensional

/-- The carriers of a restricted tensor product. -/
abbrev restrictTensorEquiv (N M : ModuleCat.{u} H) :
    (ModuleCat.restrictScalars (ringHomOf j)).obj N ⊗[k]
        (ModuleCat.restrictScalars (ringHomOf j)).obj M ≃ₗ[k] N ⊗[k] M :=
  TensorProduct.congr (restrictEquiv j N) (restrictEquiv j M)

/-- The identification of the carriers commutes with the action of `K`, as `j` respects the
comultiplication. -/
theorem restrictTensorEquiv_tensorRep (N M : ModuleCat.{u} H) (a : K)
    (z : (ModuleCat.restrictScalars (ringHomOf j)).obj N ⊗[k]
      (ModuleCat.restrictScalars (ringHomOf j)).obj M) :
    restrictTensorEquiv j N M
        (Hopf.tensorRep (moduleRep ((ModuleCat.restrictScalars (ringHomOf j)).obj N))
          (moduleRep ((ModuleCat.restrictScalars (ringHomOf j)).obj M)) a z) =
      Hopf.tensorRep (moduleRep N) (moduleRep M) (j a) (restrictTensorEquiv j N M z) := by
  have key : ∀ t : K ⊗[k] K, restrictTensorEquiv j N M
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (M := (ModuleCat.restrictScalars (ringHomOf j)).obj N)
          (N := (ModuleCat.restrictScalars (ringHomOf j)).obj M)
          (Algebra.TensorProduct.map
            (moduleRep ((ModuleCat.restrictScalars (ringHomOf j)).obj N))
            (moduleRep ((ModuleCat.restrictScalars (ringHomOf j)).obj M)) t) z) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := N) (N := M)
          (Algebra.TensorProduct.map (moduleRep N) (moduleRep M)
            (TensorProduct.map (j : K →ₐ[k] H).toLinearMap (j : K →ₐ[k] H).toLinearMap t))
          (restrictTensorEquiv j N M z) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add t t' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul b c =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul n m =>
        simp [moduleRep, Module.endTensorEndAlgHom_apply, restrictTensorEquiv]
        rfl
  refine (key (comul a)).trans ?_
  rw [show TensorProduct.map (j : K →ₐ[k] H).toLinearMap (j : K →ₐ[k] H).toLinearMap (comul a) =
    comul (j a) from CoalgHomClass.map_comp_comul_apply j a]
  rfl

/-- **Restriction commutes with the tensor product.** -/
def restrictTensorIso (N M : ModuleCat.{u} H) :
    (ModuleCat.restrictScalars (ringHomOf j)).obj ((tensorRightFunctor k M).obj N) ≅
      (tensorRightFunctor k ((ModuleCat.restrictScalars (ringHomOf j)).obj M)).obj
        ((ModuleCat.restrictScalars (ringHomOf j)).obj N) :=
  let e : TensorCarrier k ((ModuleCat.restrictScalars (ringHomOf j)).obj N)
        ((ModuleCat.restrictScalars (ringHomOf j)).obj M) ≃ₗ[K]
      (ModuleCat.restrictScalars (ringHomOf j)).obj (tensorObj k N M) :=
    { (restrictTensorEquiv j N M).toAddEquiv with
      map_smul' := fun a z => restrictTensorEquiv_tensorRep j N M a z }
  e.toModuleIso.symm

/-- Syzygy classes restrict to syzygy classes. -/
theorem IsSyzygyClass.comap
    (hproj : ∀ P : ModuleCat.{u} H, Projective P →
      Projective ((ModuleCat.restrictScalars (ringHomOf j)).obj P))
    {d : ℕ} {Ω : ModuleCat.{u} H} {e : Ext.{u} (trivialModule k H) Ω d}
    (he : IsSyzygyClass k H e) :
    IsSyzygyClass k K ((Ext.mk₀ (comapTrivialIso j).inv).comp
      (e.mapExactFunctor (ModuleCat.restrictScalars (ringHomOf j))) (zero_add d)) := by
  induction he with
  | of_iso e =>
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    exact .of_iso ((comapTrivialIso j).symm ≪≫
      (ModuleCat.restrictScalars (ringHomOf j)).mapIso e)
  | @comp_extClass d S hS hP hfin e he ih =>
    have := hfin
    have h := IsSyzygyClass.comp_extClass
      (hS.map_of_exact (ModuleCat.restrictScalars.{u} (ringHomOf j)))
      (hproj _ hP) (finiteDimensional_restrict j S.X₂) ih
    have hassoc := Ext.comp_assoc (a₁ := 0) (a₂ := d) (a₃ := 1) (a₁₂ := d) (a₂₃ := d + 1)
      (a := d + 1) (Ext.mk₀ (comapTrivialIso j).inv)
      (e.mapExactFunctor (ModuleCat.restrictScalars.{u} (ringHomOf j)))
      (hS.map_of_exact (ModuleCat.restrictScalars.{u} (ringHomOf j))).extClass
      (zero_add d) rfl (by lia)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact hassoc ▸ h

/-- **A kernel module restricts to a kernel module of the pulled back class.** -/
theorem IsClassKernel.comap
    (hproj : ∀ P : ModuleCat.{u} H, Projective P →
      Projective ((ModuleCat.restrictScalars (ringHomOf j)).obj P))
    {ψ : EvenClass k H} {L : ModuleCat.{u} H} (hL : IsClassKernel ψ L) :
    IsClassKernel (ψ.comap j) ((ModuleCat.restrictScalars (ringHomOf j)).obj L) := by
  obtain ⟨Ω, i, f, w, hS, e, he, hψ⟩ := hL
  let F := ModuleCat.restrictScalars.{u} (ringHomOf j)
  have w' : F.map i ≫ F.map f ≫ (comapTrivialIso j).hom = 0 := by
    rw [← Category.assoc, ← Functor.map_comp, w, Functor.map_zero, zero_comp]
  refine ⟨F.obj Ω, F.map i, F.map f ≫ (comapTrivialIso j).hom, w',
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := (ShortComplex.mk i f w).map F) (Iso.refl _) (Iso.refl _)
        (comapTrivialIso j)
        ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _))
      (hS.map_of_exact F),
    _, he.comap j hproj, ?_⟩
  show _ = ExtAlgebra.mapToComponent k F (comapTrivialIso j) ψ.degree ψ.cls
  rw [ExtAlgebra.mapToComponent_apply, ← hψ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero (e.mapExactFunctor F), Ext.mk₀_comp_mk₀]
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

end GarsideBaxter.FiniteGeneration
