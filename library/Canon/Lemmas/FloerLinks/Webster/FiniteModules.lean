/-
Kernels and cokernels of finite-dimensional graded modules, on elements.
-/
import Canon.Lemmas.FloerLinks.Homology.BoundedResolution
import Canon.Lemmas.FloerLinks.Webster.ModAbelian
import Canon.Lemmas.FloerLinks.Webster.SimpleOuter
import Canon.Lemmas.GradedModule.Cokernel

/-!
# Finite-dimensional graded modules

In the category of finite-dimensional graded modules over a graded algebra the kernels, the
epimorphisms and the short exact sequences are those of the underlying modules. So a class of
resolvable modules that contains the graded simple modules killed by an ideal contains all the
modules killed by it.

## Main results

* `FloerLinks.Webster.exists_iso_kernel`: kernels of the underlying maps are kernels.
* `FloerLinks.Webster.isResolvable_of_simples`: from the simple modules to all modules.
-/

universe u v

open CategoryTheory Limits GradedModuleCatB

noncomputable section

namespace FloerLinks.Webster

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

/-- An injective map of finite-dimensional graded modules is a monomorphism. -/
theorem mono_of_injective_hom {X Y : (isFiniteDimensional k 𝒜).FullSubcategory} (f : X ⟶ Y)
    (hf : Function.Injective f.hom.1) : Mono f :=
  ⟨fun _ _ w => ObjectProperty.hom_ext _ (hom_ext_apply fun x =>
    hf (congrArg (fun m => m.hom.1 x) w))⟩

/-- A surjective map of graded modules is an epimorphism. -/
theorem epi_of_surjective_graded {X Y : GradedModuleCatB 𝒜} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) : Epi f :=
  ⟨fun _ _ w => hom_ext_apply fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun m : X ⟶ _ => m.1 x) w⟩

/-- The graded module of a homogeneous submodule of a finite-dimensional one. -/
def finiteSubObj (X : (isFiniteDimensional k 𝒜).FullSubcategory) {N : Submodule A X.obj}
    (hN : X.obj.IsHomogeneous N) : (isFiniteDimensional k 𝒜).FullSubcategory :=
  ⟨subObj N hN,
    haveI : Mono (subObjι N hN) := ⟨fun _ _ w => hom_ext_apply fun x =>
      Subtype.val_injective (congrArg (fun m : _ ⟶ X.obj => m.1 x) w)⟩
    isFiniteDimensional_of_mono (subObjι N hN) X.property⟩

/-- The inclusion of a homogeneous submodule. -/
def finiteSubObjι (X : (isFiniteDimensional k 𝒜).FullSubcategory) {N : Submodule A X.obj}
    (hN : X.obj.IsHomogeneous N) : finiteSubObj X hN ⟶ X :=
  ObjectProperty.homMk (subObjι N hN)

/-- The kernel of a map is its kernel on elements. -/
theorem exact_kernel_ι {X Y : (isFiniteDimensional k 𝒜).FullSubcategory} (f : X ⟶ Y) :
    Function.Exact (kernel.ι f).hom.1 f.hom.1 ∧ Function.Injective (kernel.ι f).hom.1 := by
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, ?_⟩
  · let a := finiteSubObjι X (isHomogeneous_ker f.hom)
    have ha : a ≫ f = 0 :=
      ObjectProperty.hom_ext _ (hom_ext_apply fun z => LinearMap.mem_ker.1 z.2)
    exact ⟨(kernel.lift f a ha).hom.1 ⟨x, hx⟩,
      congrArg (fun m => m.hom.1 (⟨x, hx⟩ : subObj _ (isHomogeneous_ker f.hom)))
        (kernel.lift_ι f a ha)⟩
  · rintro ⟨z, rfl⟩
    exact congrArg (fun m => m.hom.1 z) (kernel.condition f)
  · let b := finiteSubObjι (kernel f) (isHomogeneous_ker (kernel.ι f).hom)
    have hb : b = 0 := (cancel_mono (kernel.ι f)).1
      (ObjectProperty.hom_ext _ (hom_ext_apply fun z => by
        show (kernel.ι f).hom.1 z.1 =
          ((0 : finiteSubObj (kernel f) _ ⟶ kernel f) ≫ kernel.ι f).hom.1 z
        rw [zero_comp]
        exact LinearMap.mem_ker.1 z.2))
    exact LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun z hz =>
      congrArg (fun m => m.hom.1 (⟨z, hz⟩ : subObj _ (isHomogeneous_ker (kernel.ι f).hom))) hb)

/-- An epimorphism of finite-dimensional graded modules is surjective. -/
theorem surjective_of_epi_finite {X Y : (isFiniteDimensional k 𝒜).FullSubcategory} (f : X ⟶ Y)
    [Epi f] : Function.Surjective f.hom.1 :=
  GradedModuleCatB.surjective_of_epi (fun g hN =>
    haveI := epi_of_surjective_graded (cokernelπ g) (Submodule.mkQ_surjective _)
    isFiniteDimensional_of_epi (cokernelπ g) hN) f

/-- An injective map onto the kernel of another one is the kernel. -/
theorem exists_iso_kernel {X Y Z : (isFiniteDimensional k 𝒜).FullSubcategory} (f : X ⟶ Y)
    (g : Y ⟶ Z) (hf : Function.Injective f.hom.1) (hfg : Function.Exact f.hom.1 g.hom.1) :
    ∃ e : X ≅ kernel g, e.hom ≫ kernel.ι g = f := by
  have hw : f ≫ g = 0 := ObjectProperty.hom_ext _ (hom_ext_apply fun x => (hfg _).2 ⟨x, rfl⟩)
  let κ := kernel.lift g f hw
  have hκ : ∀ x, (kernel.ι g).hom.1 (κ.hom.1 x) = f.hom.1 x := fun x =>
    congrArg (fun m => m.hom.1 x) (kernel.lift_ι g f hw)
  obtain ⟨hexact, hinj⟩ := exact_kernel_ι g
  have : Mono κ := mono_of_injective_hom κ fun x y h =>
    hf (by rw [← hκ, ← hκ, h])
  have : Epi κ := GradedModuleCatB.epi_of_surjective κ fun z => by
    obtain ⟨x, hx⟩ := (hfg _).1 ((hexact _).2 ⟨z, rfl⟩)
    exact ⟨x, hinj (by rw [hκ, hx])⟩
  have : IsIso κ := isIso_of_mono_of_epi κ
  exact ⟨asIso κ, kernel.lift_ι g f hw⟩

/-- A short exact sequence on elements is short exact. -/
theorem shortExact_of_function_exact {X Y Z : (isFiniteDimensional k 𝒜).FullSubcategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : Function.Injective f.hom.1)
    (hfg : Function.Exact f.hom.1 g.hom.1) (hg : Function.Surjective g.hom.1) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨e, he⟩ := exists_iso_kernel f g hf hfg
  have hw : f ≫ g = 0 := by rw [← he, Category.assoc, kernel.condition, comp_zero]
  have : Mono f := mono_of_injective_hom f hf
  have : Epi g := GradedModuleCatB.epi_of_surjective g hg
  have hk : IsLimit (KernelFork.ofι f hw) :=
    (kernelIsKernel g).ofIsoLimit (Fork.ext e.symm (by simp [← he]))
  exact ⟨hw, { exact := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk f g hw) hk }⟩

/-- **From the simple modules to all modules.** Let the graded simple modules killed by an ideal
that vanish up to `m` be resolvable at `m - c`; then so are all the finite-dimensional graded
modules killed by it that vanish up to `m`. -/
theorem isResolvable_of_simples {Low : ℤ → ObjectProperty (isFiniteDimensional k 𝒜).FullSubcategory}
    (hsum : ∀ n X Y, Low n X → Low n Y → Low n (X ⊞ Y))
    (hzero : ∀ n X, IsZero X → Low n X) {D : ℤ} (s : Set A) (m c : ℤ)
    (h : ∀ L : (isFiniteDimensional k 𝒜).FullSubcategory, L.obj.IsSimple →
      (∀ j ≤ m, L.obj.deg j = ⊥) → (∀ a ∈ s, ∀ v : L.obj, a • v = 0) →
        FloerLinks.IsResolvable Low D (m - c) L)
    (M : (isFiniteDimensional k 𝒜).FullSubcategory) (hM : ∀ j ≤ m, M.obj.deg j = ⊥)
    (hs : ∀ a ∈ s, ∀ v : M.obj, a • v = 0) : FloerLinks.IsResolvable Low D (m - c) M := by
  induction hd : Module.finrank k (Base M.obj) using Nat.strong_induction_on generalizing M with
  | h d ih =>
    by_cases h0 : ∃ x : M.obj, x ≠ 0
    swap
    · push Not at h0
      exact isResolvable_of_isZero hzero _ ((IsZero.iff_id_eq_zero _).2
        (ObjectProperty.hom_ext _ (hom_ext_apply fun x => (h0 x).trans (h0 _).symm)))
    have : Module.Finite k (Base M.obj) := M.property
    obtain ⟨Y, f, hY, hYfin, hf⟩ := exists_isSimple_mono (k := k) h0
    have hR : M.obj.IsHomogeneous (LinearMap.range f.1) :=
      (isHomogeneous_iff_component_mem _).2 (component_mem_range f)
    let q := quotObjπ _ hR
    have : Epi q := epi_of_surjective_graded q (quotObjπ_surjective _ hR)
    let L : (isFiniteDimensional k 𝒜).FullSubcategory := ⟨Y, hYfin⟩
    let N : (isFiniteDimensional k 𝒜).FullSubcategory :=
      ⟨quotObj _ hR, isFiniteDimensional_of_epi q M.property⟩
    obtain ⟨w, hw⟩ := shortExact_of_function_exact (ObjectProperty.homMk f : L ⟶ M)
      (ObjectProperty.homMk q : M ⟶ N) hf
      (fun x => (Submodule.Quotient.mk_eq_zero _).trans LinearMap.mem_range)
      (quotObjπ_surjective _ hR)
    refine isResolvable_of_shortExact hsum hw (h L hY (fun j hj => ?_) fun a ha v => hf ?_)
      (ih _ ?_ N (fun j hj => ?_) (fun a ha v => ?_) rfl)
    · refine (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => hf ?_
      have h1 := f.2 j y hy
      rw [hM j hj, AddSubgroup.mem_bot] at h1
      rw [h1, map_zero]
    · rw [map_smul, hs a ha, map_zero]
    · -- the quotient by a nonzero submodule is smaller
      rw [← hd]
      obtain ⟨y, hy⟩ := hY.1
      have hker : LinearMap.ker (Base.map (k := k) q) ≠ ⊥ := fun hbot => hy (hf (by
        rw [map_zero]
        exact (Submodule.eq_bot_iff _).1 hbot (f.1 y)
          ((Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self f.1 y))))
      have hrn := LinearMap.finrank_range_add_finrank_ker (Base.map (k := k) q)
      have hpos : 0 < Module.finrank k (LinearMap.ker (Base.map (k := k) q)) :=
        Nat.pos_of_ne_zero fun h0 => hker (Submodule.finrank_eq_zero.1 h0)
      rw [LinearMap.range_eq_top.2
        (show Function.Surjective (Base.map (k := k) q) from quotObjπ_surjective _ hR),
        finrank_top] at hrn
      exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right hpos) hrn
    · refine (AddSubgroup.eq_bot_iff_forall _).2 ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hM j hj] at hx
      rw [(AddSubgroup.mem_bot.1 hx : x = 0)]
      exact map_zero _
    · obtain ⟨x, rfl⟩ := quotObjπ_surjective _ hR v
      rw [← map_smul, hs a ha, map_zero]

end FloerLinks.Webster

end
