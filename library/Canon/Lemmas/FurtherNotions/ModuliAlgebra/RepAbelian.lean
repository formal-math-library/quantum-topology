/-
The locally finite-dimensional objects of `Rep_q(G)` form an abelian category.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepColimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# The abelian category of locally finite-dimensional objects of `Rep_q(G)`

* `exists_isLimit_kernelFork`: the kernel of a morphism is the kernel of its linear map.
* `isIso_of_bijective`, `injective_of_mono`: isomorphisms and monomorphisms on vector spaces.
* `exists_abelian`: the category is abelian, with the addition of morphisms of `Rep_q(G)`.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace FurtherNotions.ModuliAlgebra

open QuantumGroup

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

/-- A bijective morphism is an isomorphism. -/
theorem isIso_of_bijective {X Y : LocallyFiniteLusztigRep G k q} (f : X ⟶ Y)
    (hf : Function.Bijective f.hom.1) : IsIso f := by
  let e : X.obj ≅ Y.obj := LusztigRep.isoOfLinearEquiv (LinearEquiv.ofBijective f.hom.1 hf)
    f.hom.2.1 f.hom.2.2 fun x w hw => X.obj.symm_mem_weight _ f.hom.2.2 hw
  exact ⟨ObjectProperty.homMk e.inv, ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (LinearMap.ext fun v => LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective f.hom.1 hf) v)),
    ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (LinearMap.ext fun v => LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective f.hom.1 hf) v))⟩

instance : (underlying G k q).ReflectsIsomorphisms :=
  ⟨fun f _ => isIso_of_bijective f (ConcreteCategory.bijective_of_isIso ((underlying G k q).map f))⟩

instance : (underlying G k q).Additive :=
  ⟨rfl⟩

/-- A subspace that is the sum of its homogeneous parts contains the components of its
vectors. -/
theorem proj_mem_of_le {X : LusztigRep G k q} {N : Submodule k X.V}
    (hN : N ≤ ⨆ x, N ⊓ X.weight x) (x : Λ) {v : X.V} (hv : v ∈ N) : X.proj x v ∈ N := by
  have h : (⨆ y, N ⊓ X.weight y) ≤ N.comap (X.proj x) := iSup_le fun y w hw => by
    rw [Submodule.mem_comap]
    by_cases hy : y = x
    · subst hy
      rw [X.proj_of_mem hw.2]
      exact hw.1
    · rw [X.proj_of_mem_of_ne hw.2 hy]
      exact zero_mem _
  exact h (hN hv)

/-- A subspace that contains the components of its vectors is the sum of its homogeneous
parts. -/
theorem le_iSup_inf_of_proj_mem {X : LusztigRep G k q} {N : Submodule k X.V}
    (hN : ∀ x, ∀ v ∈ N, X.proj x v ∈ N) : N ≤ ⨆ x, N ⊓ X.weight x := fun v hv => by
  rw [← X.sum_proj_support v]
  exact Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem x ⟨hN x v hv, X.proj_mem x v⟩

/-- An object of `Rep_q(G)` that maps injectively to a locally finite-dimensional one is locally
finite-dimensional. -/
theorem isLocallyFiniteDim_of_injective {X Y : LusztigRep G k q} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (hY : LusztigRep.isLocallyFiniteDim G k q Y) :
    LusztigRep.isLocallyFiniteDim G k q X := fun v => by
  obtain ⟨N, hv, hN, hNρ, hNW⟩ := hY (f.1 v)
  refine ⟨N.comap f.1, hv, ?_, fun a w hw => ?_, le_iSup_inf_of_proj_mem fun x w hw => ?_⟩
  · exact Module.Finite.of_injective (f.1.restrict fun _ h => h) fun a b h =>
      Subtype.ext (hf (congrArg Subtype.val h))
  · have h := LinearMap.congr_fun (f.2.1 a) w
    exact (congrArg (· ∈ N) h).mpr (hNρ a _ hw)
  · have h := LinearMap.congr_fun (X.comp_proj f.2.2 x) w
    exact (congrArg (· ∈ N) h).mpr (proj_mem_of_le hNW x hw)

/-- The kernel of the linear map under a morphism is a kernel. -/
theorem exists_isLimit_kernelFork {X Y : LocallyFiniteLusztigRep G k q} (f : X ⟶ Y) :
    ∃ s : KernelFork f, Nonempty (IsLimit s) ∧
      Nonempty (IsLimit ((underlying G k q).mapCone s)) := by
  have hρ : ∀ a, ∀ v ∈ LinearMap.ker f.hom.1, X.obj.ρ a v ∈ LinearMap.ker f.hom.1 :=
    fun a v hv => by
      have h := LinearMap.congr_fun (f.hom.2.1 a) v
      exact h.trans ((congrArg (Y.obj.ρ a) hv).trans (map_zero _))
  have hp : ∀ x, ∀ v ∈ LinearMap.ker f.hom.1, X.obj.proj x v ∈ LinearMap.ker f.hom.1 :=
    fun x v hv => by
      have h := LinearMap.congr_fun (X.obj.comp_proj f.hom.2.2 x) v
      exact h.trans ((congrArg (Y.obj.proj x) hv).trans (map_zero _))
  let Z : LocallyFiniteLusztigRep G k q := ⟨X.obj.restrict _ hρ hp,
    isLocallyFiniteDim_of_injective (X.obj.restrictι _ hρ hp) Subtype.val_injective X.property⟩
  let i : Z ⟶ X := ObjectProperty.homMk (X.obj.restrictι _ hρ hp)
  have hi : i ≫ f = 0 := ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (LinearMap.ext fun v => v.2))
  have : Mono i := (underlying G k q).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 Subtype.val_injective)
  refine ⟨KernelFork.ofι i hi, ⟨KernelFork.IsLimit.ofι' i hi fun {W} g hg => ?_⟩,
    ⟨(KernelFork.isLimitMapConeEquiv _ _).symm (ModuleCat.kernelIsLimit _)⟩⟩
  have hg' : ∀ v, f.hom.1 (g.hom.1 v) = 0 := fun v =>
    LinearMap.congr_fun (congrArg (fun h : W ⟶ Y => h.hom.1) hg) v
  exact ⟨ObjectProperty.homMk ⟨g.hom.1.codRestrict _ hg',
    fun a => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (g.hom.2.1 a) v),
    fun x v hv => g.hom.2.2 x v hv⟩, rfl⟩

/-- Kernels are computed on the underlying vector spaces. -/
theorem preservesKernel_underlying {X Y : LocallyFiniteLusztigRep G k q} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0) (underlying G k q) := by
  obtain ⟨s, ⟨hs⟩, ⟨hs'⟩⟩ := exists_isLimit_kernelFork f
  exact preservesLimit_of_preserves_limit_cone hs hs'

/-- A monomorphism is injective. -/
theorem injective_of_mono {X Y : LocallyFiniteLusztigRep G k q} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.1 := by
  have := hasColimits G k q
  have : HasZeroObject (LocallyFiniteLusztigRep G k q) :=
    hasZeroObject_of_hasInitial_object
  have := fun {X Y : LocallyFiniteLusztigRep G k q} (f : X ⟶ Y) => preservesKernel_underlying f
  have := NormalEpiCategory.preservesMonomorphisms_of_preservesKernels (underlying G k q)
  exact (ModuleCat.mono_iff_injective ((underlying G k q).map f)).1 inferInstance

variable (G k q) in
/-- **The locally finite-dimensional objects of `Rep_q(G)` form an abelian category**, with the
addition of morphisms of `Rep_q(G)`. -/
theorem exists_abelian : ∃ h : Abelian (LocallyFiniteLusztigRep G k q),
    h.toPreadditive = Preadditive.fullSubcategory _ := by
  have := hasColimits G k q
  have := preservesColimits_underlying G k q
  have : HasKernels (LocallyFiniteLusztigRep G k q) := ⟨fun f => by
    obtain ⟨s, ⟨hs⟩, -⟩ := exists_isLimit_kernelFork f
    exact ⟨⟨s, hs⟩⟩⟩
  have := fun {X Y : LocallyFiniteLusztigRep G k q} (f : X ⟶ Y) => preservesKernel_underlying f
  have : HasFiniteCoproducts (LocallyFiniteLusztigRep G k q) := inferInstance
  have : HasFiniteBiproducts (LocallyFiniteLusztigRep G k q) :=
    HasFiniteBiproducts.of_hasFiniteCoproducts
  have : ∀ {X Y : LocallyFiniteLusztigRep G k q} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := fun f => by
    have := IsIso.of_isIso_fac_right (Abelian.PreservesCoimage.hom_coimageImageComparison
      (underlying G k q) f).symm
    exact isIso_of_reflects_iso _ (underlying G k q)
  exact ⟨Abelian.ofCoimageImageComparisonIsIso, rfl⟩

end FurtherNotions.ModuliAlgebra

end
