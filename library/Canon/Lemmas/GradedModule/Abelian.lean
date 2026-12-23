import Canon.Lemmas.GradedModule.Cokernel
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Graded modules form an abelian category

The kernel of a morphism of graded modules is stable under the homogeneous components, so it is
a graded module; with the cokernels of `Canon.Lemmas.GradedModule.Cokernel` this makes the
category of graded modules abelian. Over a Noetherian ring the kernels and cokernels of
morphisms of finitely generated graded modules are again finitely generated.

* `GradedModuleCatB.kernelObj f`, `GradedModuleCatB.kernelι f`: the kernel of a morphism.
* `GradedModuleCatB.map_component`: morphisms commute with the homogeneous components.
* `GradedModuleCatB.abelian`: the category of graded modules is abelian.
* `GradedModuleCatB.finite_kernelObj`: over a Noetherian ring a kernel in a finitely generated
  graded module is finitely generated.
-/

universe u w

open CategoryTheory CategoryTheory.Limits DirectSum

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {M N : GradedModuleCatB 𝒜}

/-- A morphism of graded modules commutes with taking the component of a given degree. -/
theorem map_component (f : M ⟶ N) (n : ℤ) (x : M) :
    f.1 (GradedModule.component M.isInternal n x) =
      GradedModule.component N.isInternal n (f.1 x) := by
  induction x using GradedModule.induction_of_isInternal M.isInternal with
  | zero => simp
  | homogeneous l x hx =>
    by_cases h : l = n
    · subst h
      rw [GradedModule.component_of_mem M.isInternal hx,
        GradedModule.component_of_mem N.isInternal (hom_mem_deg f hx)]
    · rw [GradedModule.component_of_mem_ne M.isInternal hx h,
        GradedModule.component_of_mem_ne N.isInternal (hom_mem_deg f hx) h, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

section Kernel

variable (f : M ⟶ N)

/-- The kernel of a morphism contains the homogeneous components of its elements. -/
theorem component_mem_ker (n : ℤ) (x : M) (hx : x ∈ LinearMap.ker f.1) :
    GradedModule.component M.isInternal n x ∈ LinearMap.ker f.1 := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [map_component, hx, map_zero]

/-- The kernel of a morphism of graded modules, graded by its intersections with the
homogeneous components. -/
noncomputable def kernelObj : GradedModuleCatB 𝒜 where
  carrier := LinearMap.ker f.1
  deg n := (M.deg n).comap (LinearMap.ker f.1).subtype.toAddMonoidHom
  isInternal := by
    refine IdemModule.isInternal_of_proj _
      (fun n =>
        { toFun := fun x => ⟨GradedModule.component M.isInternal n x, component_mem_ker f n x x.2⟩
          map_zero' := Subtype.ext (by simp)
          map_add' := fun x y => Subtype.ext (by simp) })
      (fun n x => GradedModule.component_mem M.isInternal n (x : M))
      (fun n x hx => Subtype.ext (GradedModule.component_of_mem M.isInternal hx))
      (fun i j hij x hx =>
        Subtype.ext (GradedModule.component_of_mem_ne M.isInternal hx hij)) (fun x => ?_)
    obtain ⟨s, hs⟩ := GradedModule.exists_sum_component M.isInternal (x : M)
    refine ⟨s, Subtype.ext ?_⟩
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hs
  smul_mem ha hm := M.smul_mem ha hm

/-- The inclusion of the kernel. -/
noncomputable def kernelι : kernelObj f ⟶ M :=
  ofLinearMap (LinearMap.ker f.1).subtype fun _ _ hx => hx

/-- The inclusion of the kernel followed by the morphism is zero. -/
theorem kernelι_comp : kernelι f ≫ f = 0 :=
  hom_ext_apply fun x => x.2

/-- The morphism followed by the projection onto its cokernel is zero. -/
theorem comp_cokernelπ : f ≫ cokernelπ f = 0 :=
  hom_ext_apply fun x => (cokernelπ_apply_eq_zero_iff f _).2 ⟨x, rfl⟩

/-- The kernel is a kernel. -/
noncomputable def kernelIsLimit : IsLimit (KernelFork.ofι (kernelι f) (kernelι_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg => ofLinearMap (g.1.codRestrict _ fun x => congrArg (fun j : _ ⟶ N => j.1 x) hg)
      fun n x hx => g.2 n x hx)
    (fun _ _ => rfl)
    (fun _ _ _ hm => hom_ext_apply fun x => Subtype.ext (congrArg (fun j : _ ⟶ M => j.1 x) hm))

/-- The cokernel is a cokernel. -/
noncomputable def cokernelIsColimit :
    IsColimit (CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => ofLinearMap ((LinearMap.range f.1).liftQ g.1 (by
      rintro _ ⟨x, rfl⟩
      exact congrArg (fun j : M ⟶ _ => j.1 x) hg)) fun n x hx => by
        obtain ⟨x, hx', rfl⟩ := hx
        exact g.2 n x hx')
    (fun _ _ => rfl)
    (fun _ _ _ hm => hom_ext_apply fun x => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact congrArg (fun j : N ⟶ _ => j.1 x) hm)

/-- A monomorphism of graded modules is injective. -/
theorem injective_of_mono [Mono f] : Function.Injective f.1 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : kernelι f = 0 := (cancel_mono f).1 ((kernelι_comp f).trans zero_comp.symm)
  exact congrArg (fun j : kernelObj f ⟶ M => j.1 ⟨x, hx⟩) h

/-- An epimorphism of graded modules is surjective. -/
theorem surjective_of_epi_hom [Epi f] : Function.Surjective f.1 := by
  intro y
  have h : cokernelπ f = 0 := (cancel_epi f).1 ((comp_cokernelπ f).trans comp_zero.symm)
  exact (cokernelπ_apply_eq_zero_iff f y).1 (congrArg (fun j : N ⟶ cokernelObj f => j.1 y) h)

/-- A morphism with values in the image of a monomorphism factors through it. -/
theorem exists_lift_of_mono [Mono f] {W : GradedModuleCatB 𝒜} (g : W ⟶ N)
    (hg : ∀ x, g.1 x ∈ LinearMap.range f.1) : ∃ l : W ⟶ M, l ≫ f = g := by
  let e := LinearEquiv.ofInjective f.1 (injective_of_mono f)
  let l : W →ₗ[A] M := e.symm.toLinearMap.comp (g.1.codRestrict (LinearMap.range f.1) hg)
  have hl : ∀ x, f.1 (l x) = g.1 x := fun x =>
    LinearEquiv.ofInjective_symm_apply (h := injective_of_mono f) f.1 _
  refine ⟨ofLinearMap l fun n x hx => ?_, hom_ext_apply hl⟩
  have h : GradedModule.component M.isInternal n (l x) = l x := injective_of_mono f (by
    rw [map_component, hl, GradedModule.component_of_mem N.isInternal (g.2 n x hx)])
  exact h ▸ GradedModule.component_mem M.isInternal n (l x)

/-- A morphism that vanishes on the kernel of an epimorphism factors through it. -/
theorem exists_desc_of_epi [Epi f] {W : GradedModuleCatB 𝒜} (g : M ⟶ W)
    (hg : ∀ x, f.1 x = 0 → g.1 x = 0) : ∃ d : N ⟶ W, f ≫ d = g := by
  let e := f.1.quotKerEquivOfSurjective (surjective_of_epi_hom f)
  let d : N →ₗ[A] W :=
    ((LinearMap.ker f.1).liftQ g.1 fun x hx => hg x hx).comp e.symm.toLinearMap
  have hd : ∀ x, d (f.1 x) = g.1 x := fun x => by
    show (LinearMap.ker f.1).liftQ g.1 (fun x hx => hg x hx) (e.symm (f.1 x)) = g.1 x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨ofLinearMap d fun n y hy => ?_, hom_ext_apply hd⟩
  obtain ⟨x, rfl⟩ := surjective_of_epi_hom f y
  have hx : f.1 (GradedModule.component M.isInternal n x) = f.1 x := by
    rw [map_component, GradedModule.component_of_mem N.isInternal hy]
  rw [← hx, hd]
  exact g.2 n _ (GradedModule.component_mem M.isInternal n x)

/-- A monomorphism is the kernel of the projection onto its cokernel. -/
@[instance_reducible]
noncomputable def normalMono [Mono f] : NormalMono f where
  Z := cokernelObj f
  g := cokernelπ f
  w := comp_cokernelπ f
  isLimit := KernelFork.IsLimit.ofι _ _
    (fun g hg => (exists_lift_of_mono f g fun x => (cokernelπ_apply_eq_zero_iff f _).1
      (congrArg (fun j : _ ⟶ cokernelObj f => j.1 x) hg)).choose)
    (fun g hg => (exists_lift_of_mono f g fun x => (cokernelπ_apply_eq_zero_iff f _).1
      (congrArg (fun j : _ ⟶ cokernelObj f => j.1 x) hg)).choose_spec)
    (fun g hg _ hm => (cancel_mono f).1 (hm.trans (exists_lift_of_mono f g fun x =>
      (cokernelπ_apply_eq_zero_iff f _).1
        (congrArg (fun j : _ ⟶ cokernelObj f => j.1 x) hg)).choose_spec.symm))

/-- An epimorphism is the cokernel of the inclusion of its kernel. -/
@[instance_reducible]
noncomputable def normalEpi [Epi f] : NormalEpi f where
  W := kernelObj f
  g := kernelι f
  w := kernelι_comp f
  isColimit := CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => (exists_desc_of_epi f g fun x hx =>
      congrArg (fun j : kernelObj f ⟶ _ => j.1 ⟨x, hx⟩) hg).choose)
    (fun g hg => (exists_desc_of_epi f g fun x hx =>
      congrArg (fun j : kernelObj f ⟶ _ => j.1 ⟨x, hx⟩) hg).choose_spec)
    (fun g hg _ hm => (cancel_epi f).1 (hm.trans (exists_desc_of_epi f g fun x hx =>
      congrArg (fun j : kernelObj f ⟶ _ => j.1 ⟨x, hx⟩) hg).choose_spec.symm))

/-- Over a Noetherian ring the kernel of a morphism out of a finitely generated graded module
is finitely generated. -/
theorem finite_kernelObj [IsNoetherianRing A] [Module.Finite A M] :
    Module.Finite A (kernelObj f) :=
  haveI : IsNoetherian A M := isNoetherian_of_isNoetherianRing_of_finite A M
  inferInstanceAs (Module.Finite A (LinearMap.ker f.1))

end Kernel

/-- Graded modules over a graded ring, with the degree-preserving linear maps, form an abelian
category. -/
noncomputable instance abelian : Abelian (GradedModuleCatB 𝒜) where
  has_finite_products := hasFiniteProducts_of_has_binary_and_terminal
  has_kernels := ⟨fun f => ⟨⟨⟨_, kernelIsLimit f⟩⟩⟩⟩
  has_cokernels := ⟨fun f => ⟨⟨⟨_, cokernelIsColimit f⟩⟩⟩⟩
  normalMonoOfMono f _ := ⟨normalMono f⟩
  normalEpiOfEpi f _ := ⟨normalEpi f⟩

end GradedModuleCatB
