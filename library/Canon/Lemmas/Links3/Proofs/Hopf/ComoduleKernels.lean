import Canon.Lemmas.Comodule.Exact
import Canon.Lemmas.Links3.Proofs.Hopf.FiniteComodules
import Canon.Other.Proofs.HopfAlgebra.Comodule.Abelian
import Canon.Published3.Comodule.Subcomodule

/-!
# Kernels and cokernels of comodule maps: two versions that agree

The proofs build the kernel and the cokernel of a map of finite-dimensional comodules by hand.  They
are the official subcomodule on the kernel of the linear map and the official quotient comodule by
its image, and their universal properties are those of Mathlib's kernel and cokernel in the official
category.

## Main results

* `toFDComod_kerObj`, `kerCoact_eq`: the kernel is the subcomodule.
* `exists_iso_kernel`: its universal property.
* `toFDComod_cokerObj`, `cokerCoact_eq`: the cokernel is the quotient comodule.
* `exists_iso_cokernel`: its universal property.
* `exists_iso_ofInjective`, `exists_iso_ofSurjective`: a comodule that injects into a comodule is a
  subcomodule, and one onto which a comodule surjects is a quotient.
-/

noncomputable section

open Canon CategoryTheory Limits
open scoped TensorProduct

universe u v

namespace Published3.Links.ComoduleKernels

open FiniteComodules (toFDComod)

variable {k : Type u} [Field k] {H : Type v} [AddCommGroup H] [Module k H] [Coalgebra k H]
  {V W : FDComodule k H} (f : V ⟶ W)

/-- The coaction keeps the kernel of a map. -/
theorem coact_mem_ker : ∀ v ∈ LinearMap.ker f.hom, ((toFDComod k H).obj V).coact v ∈
    LinearMap.range ((LinearMap.ker f.hom).subtype.rTensor H) :=
  fun v hv => FDComodule.coact_mem_range f ⟨v, hv⟩

/-- **The kernel is the subcomodule** on the kernel of the linear map. -/
theorem toFDComod_kerObj : (toFDComod k H).obj (FDComodule.kerObj f) =
    subcomodule ((toFDComod k H).obj V) (LinearMap.ker f.hom) (coact_mem_ker f) :=
  rfl

/-- The coaction on the kernel is that of the subcomodule. -/
theorem kerCoact_eq : FDComodule.kerCoact f =
    (subcomodule ((toFDComod k H).obj V) (LinearMap.ker f.hom) (coact_mem_ker f)).coact :=
  rfl

/-- The coaction keeps the image of a map. -/
theorem coact_mem_range : ∀ w ∈ LinearMap.range f.hom, ((toFDComod k H).obj W).coact w ∈
    LinearMap.range ((LinearMap.range f.hom).subtype.rTensor H) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨f.hom.rangeRestrict.rTensor H (V.coact v),
    (LinearMap.rTensor_comp_apply _ _ _ _).symm.trans (FDComodule.comm_apply f v).symm⟩

/-- **The cokernel is the quotient comodule** by the image of the linear map. -/
theorem toFDComod_cokerObj : (toFDComod k H).obj (FDComodule.cokerObj f) =
    quotientComodule ((toFDComod k H).obj W) (LinearMap.range f.hom) (coact_mem_range f) :=
  rfl

/-- The coaction on the cokernel is that of the quotient comodule. -/
theorem cokerCoact_eq : FDComodule.cokerCoact f =
    (quotientComodule ((toFDComod k H).obj W) (LinearMap.range f.hom) (coact_mem_range f)).coact :=
  rfl

/-- The image of a zero composition is zero. -/
theorem map_comp_eq_zero {U : FDComodule k H} {g : U ⟶ V} {f : V ⟶ W} (h : g ≫ f = 0) :
    (toFDComod k H).map g ≫ (toFDComod k H).map f = 0 := by
  rw [← Functor.map_comp, h, Functor.map_zero]

/-- **The universal properties of the kernels agree**: the two kernels are isomorphic over the
source, and the two factorisations of every map correspond. -/
theorem exists_iso_kernel :
    ∃ e : (toFDComod k H).obj (FDComodule.kerObj f) ≅ kernel ((toFDComod k H).map f),
      e.hom ≫ kernel.ι _ = (toFDComod k H).map (FDComodule.kerι f) ∧
      ∀ (U : FDComodule k H) (g : U ⟶ V) (h : g ≫ f = 0),
        (toFDComod k H).map ((FDComodule.kerIsLimit f).lift (KernelFork.ofι g h)) ≫ e.hom =
          (kernelIsKernel ((toFDComod k H).map f)).lift
            (KernelFork.ofι ((toFDComod k H).map g) (map_comp_eq_zero h)) := by
  have hk := kernelIsKernel ((toFDComod k H).map f)
  let e : (toFDComod k H).obj (FDComodule.kerObj f) ≅ kernel ((toFDComod k H).map f) :=
    IsLimit.conePointUniqueUpToIso (FDComod.kernelIsLimit _) hk
  have he : e.hom ≫ kernel.ι _ = (toFDComod k H).map (FDComodule.kerι f) :=
    IsLimit.conePointUniqueUpToIso_hom_comp (FDComod.kernelIsLimit _) hk WalkingParallelPair.zero
  refine ⟨e, he, fun U g h => ?_⟩
  rw [← cancel_mono (kernel.ι _), Category.assoc, he, ← Functor.map_comp]
  exact (congrArg (toFDComod k H).map ((FDComodule.kerIsLimit f).fac (KernelFork.ofι g h)
    WalkingParallelPair.zero)).trans (kernel.lift_ι _ _ (map_comp_eq_zero h)).symm

/-- **The universal properties of the cokernels agree**: the two cokernels are isomorphic under the
target, and the two factorisations of every map correspond. -/
theorem exists_iso_cokernel :
    ∃ e : cokernel ((toFDComod k H).map f) ≅ (toFDComod k H).obj (FDComodule.cokerObj f),
      cokernel.π _ ≫ e.hom = (toFDComod k H).map (FDComodule.cokerπ f) ∧
      ∀ (U : FDComodule k H) (g : W ⟶ U) (h : f ≫ g = 0),
        e.hom ≫ (toFDComod k H).map ((FDComodule.cokerIsColimit f).desc (CokernelCofork.ofπ g h)) =
          (cokernelIsCokernel ((toFDComod k H).map f)).desc
            (CokernelCofork.ofπ ((toFDComod k H).map g) (map_comp_eq_zero h)) := by
  let e : cokernel ((toFDComod k H).map f) ≅ (toFDComod k H).obj (FDComodule.cokerObj f) :=
    (cokernelIsCokernel _).coconePointUniqueUpToIso
      (FDComod.cokernelIsColimit ((toFDComod k H).map f))
  have he : cokernel.π _ ≫ e.hom = (toFDComod k H).map (FDComodule.cokerπ f) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) _ WalkingParallelPair.one
  refine ⟨e, he, fun U g h => ?_⟩
  rw [← cancel_epi (cokernel.π _), ← Category.assoc, he, ← Functor.map_comp]
  exact (congrArg (toFDComod k H).map ((FDComodule.cokerIsColimit f).fac (CokernelCofork.ofπ g h)
    WalkingParallelPair.one)).trans (cokernel.π_desc _ _ (map_comp_eq_zero h)).symm

section Transfer

variable {A : Type u} [AddCommGroup A] [Module k A] [Module.Finite k A] (V : FDComodule k H)

/-- **A comodule that injects into a comodule is a subcomodule**, the one on the image. -/
theorem exists_iso_ofInjective (f : A →ₗ[k] V) (hf : Function.Injective f)
    (c : A →ₗ[k] A ⊗[k] H) (h : f.rTensor H ∘ₗ c = V.coact ∘ₗ f) :
    ∃ hR, ∃ e : (toFDComod k H).obj (FDComodule.ofInjective V f hf c h) ≅
      subcomodule ((toFDComod k H).obj V) (LinearMap.range f) hR,
      ∀ a : A, FDComod.Hom.toLinearMap e.hom a = f.rangeRestrict a := by
  let i : FDComodule.ofInjective V f hf c h ⟶ V := ⟨f, h.symm⟩
  let S := subcomodule ((toFDComod k H).obj V) (LinearMap.range f) (coact_mem_range i)
  have hS (w : LinearMap.range f) :
      (LinearMap.range f).subtype.rTensor H (S.coact w) = V.coact w :=
    (FDComod.Hom.comm_apply (FDComod.ofStableι ((toFDComod k H).obj V) (LinearMap.range f) _ :
      S ⟶ (toFDComod k H).obj V) w).symm
  have comm : S.coact ∘ₗ f.rangeRestrict = f.rangeRestrict.rTensor H ∘ₗ c := by
    refine LinearMap.ext fun a => FDComod.rTensor_injective H
      (i := (LinearMap.range f).subtype) Subtype.val_injective ?_
    refine (hS (f.rangeRestrict a)).trans ?_
    exact (LinearMap.congr_fun h a).symm.trans (LinearMap.rTensor_comp_apply H
      (LinearMap.range f).subtype f.rangeRestrict (c a))
  have hb : Function.Bijective f.rangeRestrict :=
    ⟨fun a b hab => hf (congrArg Subtype.val hab), LinearMap.surjective_rangeRestrict f⟩
  exact ⟨coact_mem_range i, FDComod.isoOfBijective
    (M := (toFDComod k H).obj (FDComodule.ofInjective V f hf c h)) (N := S)
    (FDComod.ofHom f.rangeRestrict comm) hb, fun _ => rfl⟩

/-- **A comodule onto which a comodule surjects is a quotient comodule**, the one by the kernel. -/
theorem exists_iso_ofSurjective (f : V →ₗ[k] A) (hf : Function.Surjective f)
    (c : A →ₗ[k] A ⊗[k] H) (h : f.rTensor H ∘ₗ V.coact = c ∘ₗ f) :
    ∃ hK, ∃ e : quotientComodule ((toFDComod k H).obj V) (LinearMap.ker f) hK ≅
      (toFDComod k H).obj (FDComodule.ofSurjective V f hf c h),
      ∀ v : V, FDComod.Hom.toLinearMap e.hom ((LinearMap.ker f).mkQ v) = f v := by
  let p : V ⟶ FDComodule.ofSurjective V f hf c h := ⟨f, h.symm⟩
  let Q := quotientComodule ((toFDComod k H).obj V) (LinearMap.ker f) (coact_mem_ker p)
  have comm : c ∘ₗ (LinearMap.ker f).liftQ f le_rfl =
      ((LinearMap.ker f).liftQ f le_rfl).rTensor H ∘ₗ Q.coact := by
    refine (LinearMap.cancel_right (LinearMap.ker f).mkQ_surjective).1 (LinearMap.ext fun v => ?_)
    exact (LinearMap.congr_fun h v).symm.trans (LinearMap.rTensor_comp_apply H
      ((LinearMap.ker f).liftQ f le_rfl) (LinearMap.ker f).mkQ (V.coact v))
  have hb : Function.Bijective ((LinearMap.ker f).liftQ f le_rfl) :=
    ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl), fun a => by
      obtain ⟨v, rfl⟩ := hf a
      exact ⟨(LinearMap.ker f).mkQ v, rfl⟩⟩
  exact ⟨coact_mem_ker p, FDComod.isoOfBijective
    (M := Q) (N := (toFDComod k H).obj (FDComodule.ofSurjective V f hf c h))
    (FDComod.ofHom ((LinearMap.ker f).liftQ f le_rfl) comm) hb, fun _ => rfl⟩

end Transfer

end Published3.Links.ComoduleKernels
