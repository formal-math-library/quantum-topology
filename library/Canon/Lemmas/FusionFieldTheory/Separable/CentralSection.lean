/-
A central section of the counit of the coend of a separable tensor category.
-/
import Canon.Lemmas.SemisimpleAbelian.Schur
import Canon.Lemmas.TensorCat.Dual.CenterCoendBraiding
import Canon.Lemmas.TensorCat.Dual.CenterCoendConstruction
import Canon.Lemmas.TensorCat.Dual.SemisimpleGenerator
import Canon.TensorCat.Separable
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The central section of a separable tensor category

The centre of a rigid category with kernels has kernels, so a nonzero morphism between simple
objects of the centre is invertible. In a separable tensor category every morphism of the centre
is therefore regular: it factors as `e ≫ ψ ≫ e = e`. For the counit of the coend, an
epimorphism of the centre, this gives a central section, hence an averaging datum.

## Main results

* `FusionFieldTheory.Separable.hasKernels_drinfeldCenter`: kernels in the centre.
* `FusionFieldTheory.Separable.exists_section`: the central section.
* `FusionFieldTheory.Separable.exists_averagingDatum`: the averaging datum.
-/

namespace FusionFieldTheory.Separable

open CategoryTheory MonoidalCategory Limits TensorCat

universe w v u

variable {C : Type u} [Category.{v} C]

/-- In a rigid category with kernels, the kernel of a morphism of the centre carries the
restricted half-braiding and is its kernel in the centre, lying over the kernel in `C`. -/
theorem exists_isLimit_kernelFork [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [HasKernels C] [RigidCategory C] {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    ∃ (K : KernelFork f) (e : (DrinfeldCenter.forget C).obj K.pt ≅
        kernel ((DrinfeldCenter.forget C).map f)),
      Nonempty (IsLimit K) ∧
        (DrinfeldCenter.forget C).map K.ι = e.hom ≫ kernel.ι ((DrinfeldCenter.forget C).map f) := by
  let m := (DrinfeldCenter.forget C).map f
  let i := kernel.ι m
  have (U : C) : PreservesLimitsOfSize.{0, 0} (tensorLeft U) :=
    (tensorLeftAdjunction U Uᘁ).rightAdjoint_preservesLimits
  have (U : C) : PreservesLimitsOfSize.{0, 0} (tensorRight U) :=
    (tensorRightAdjunction (ᘁU) U).rightAdjoint_preservesLimits
  let hl (U : C) := KernelFork.mapIsLimit _ (kernelIsKernel m) (tensorLeft U)
  let hr (U : C) := KernelFork.mapIsLimit _ (kernelIsKernel m) (tensorRight U)
  have monoL (U : C) : Mono (U ◁ i) := mono_of_isLimit_fork (hl U)
  have monoR (U : C) : Mono (i ▷ U) := mono_of_isLimit_fork (hr U)
  have ex (U : C) : ∃ e : kernel m ⊗ U ≅ U ⊗ kernel m,
      e.hom ≫ U ◁ i = i ▷ U ≫ (DrinfeldCenter.halfBraiding X U).hom := by
    obtain ⟨a, ha⟩ : ∃ a : kernel m ⊗ U ⟶ U ⊗ kernel m,
        a ≫ U ◁ i = i ▷ U ≫ (DrinfeldCenter.halfBraiding X U).hom :=
      ⟨_, (KernelFork.IsLimit.lift' (hl U) _ (by
        change _ ≫ U ◁ m = 0
        rw [Category.assoc, ← DrinfeldCenter.halfBraiding_comm f U, ← comp_whiskerRight_assoc,
          kernel.condition, MonoidalPreadditive.zero_whiskerRight, zero_comp])).2⟩
    obtain ⟨b, hb⟩ : ∃ b : U ⊗ kernel m ⟶ kernel m ⊗ U,
        b ≫ i ▷ U = U ◁ i ≫ (DrinfeldCenter.halfBraiding X U).inv :=
      ⟨_, (KernelFork.IsLimit.lift' (hr U) _ (by
        change _ ≫ m ▷ U = 0
        rw [← cancel_mono (DrinfeldCenter.halfBraiding Y U).hom, Category.assoc, Category.assoc,
          DrinfeldCenter.halfBraiding_comm f U, Iso.inv_hom_id_assoc,
          ← MonoidalCategory.whiskerLeft_comp, kernel.condition,
          MonoidalPreadditive.whiskerLeft_zero, zero_comp])).2⟩
    refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
    · rw [← cancel_mono (i ▷ U), Category.assoc, hb, reassoc_of% ha, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (U ◁ i), Category.assoc, ha, reassoc_of% hb, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  choose e he using ex
  let β : HalfBraiding (kernel m) :=
    { β := e
      monoidal := fun U U' => by
        have := monoL (U ⊗ U')
        rw [← cancel_mono ((U ⊗ U') ◁ i)]
        simp only [Category.assoc]
        rw [he, DrinfeldCenter.halfBraiding_tensor, ← associator_inv_naturality_right,
          ← MonoidalCategory.whiskerLeft_comp_assoc, he,
          MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc,
          ← comp_whiskerRight_assoc, he, comp_whiskerRight_assoc,
          ← associator_inv_naturality_left_assoc]
      naturality := fun {U U'} g => by
        rw [← cancel_mono (U' ◁ i)]
        simp only [Category.assoc]
        rw [he, whisker_exchange_assoc, DrinfeldCenter.halfBraiding_naturality, ← whisker_exchange,
          reassoc_of% (he U)] }
  have comm {W : DrinfeldCenter C} (g : W ⟶ X) (l : (DrinfeldCenter.forget C).obj W ⟶ kernel m)
      (hl : l ≫ i = (DrinfeldCenter.forget C).map g) (U : C) :
      l ▷ U ≫ (e U).hom = (DrinfeldCenter.halfBraiding W U).hom ≫ U ◁ l := by
    rw [← cancel_mono (U ◁ i), Category.assoc, he, ← comp_whiskerRight_assoc, hl,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hl]
    exact DrinfeldCenter.halfBraiding_comm g U
  have lift {W : DrinfeldCenter C} (g : W ⟶ X) (hg : g ≫ f = 0) :
      ∃ l : (DrinfeldCenter.forget C).obj W ⟶ kernel m, l ≫ i = (DrinfeldCenter.forget C).map g :=
    ⟨kernel.lift m _ (congrArg (fun t => (DrinfeldCenter.forget C).map t) hg), kernel.lift_ι _ _ _⟩
  choose l hli using @lift
  let ι : DrinfeldCenter.mk (kernel m) β ⟶ X := DrinfeldCenter.homMk i fun U => (he U).symm
  exact ⟨KernelFork.ofι ι (DrinfeldCenter.hom_ext (kernel.condition m)), Iso.refl _,
    ⟨KernelFork.IsLimit.ofι _ _
      (fun g hg => DrinfeldCenter.homMk (l g hg) (comm g _ (hli g hg)))
      (fun g hg => DrinfeldCenter.hom_ext (hli g hg))
      (fun g hg h hh => DrinfeldCenter.hom_ext ((cancel_mono i).1
        ((congrArg (fun t => (DrinfeldCenter.forget C).map t) hh).trans (hli g hg).symm)))⟩,
    (Category.id_comp _).symm⟩

/-- In a rigid category with kernels, the centre has kernels. -/
theorem hasKernels_drinfeldCenter [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [HasKernels C] [RigidCategory C] : HasKernels (DrinfeldCenter C) :=
  ⟨fun f => have ⟨K, _, ⟨hK⟩, _⟩ := exists_isLimit_kernelFork f; HasLimit.mk ⟨K, hK⟩⟩

/-- In a rigid category with kernels, a monomorphism of the centre is a monomorphism of `C`. -/
theorem mono_forget_map [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [HasKernels C] [RigidCategory C] {X Y : DrinfeldCenter C} (f : X ⟶ Y) [Mono f] :
    Mono ((DrinfeldCenter.forget C).map f) := by
  obtain ⟨K, e, -, hK⟩ := exists_isLimit_kernelFork f
  refine Preadditive.mono_of_kernel_zero ((cancel_epi e.hom).1 ?_)
  rw [← hK, comp_zero, zero_of_comp_mono f K.condition]
  rfl

/-- The counit of the coend of a separable tensor category has a section that commutes with the
half-braidings: as a morphism `e` of the centre it is regular and an epimorphism. -/
theorem exists_section {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (h : IsSeparable k C) (D : CentralCoend C) :
    ∃ s : 𝟙_ C ⟶ D.pt, s ≫ D.ε = 𝟙 (𝟙_ C) ∧
      ∀ U : C, s ▷ U ≫ (D.β.β U).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ s := by
  obtain ⟨-, hmf, hMP, P, L, hinh, hss⟩ := h
  obtain ⟨rig⟩ := hmf.rigid
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have hP := hinh.preadditive_eq
  subst hP
  let e : DrinfeldCenter.mk D.pt D.β ⟶ 𝟙_ (DrinfeldCenter C) :=
    DrinfeldCenter.homMk D.ε fun U => D.ε_β U Uᘁ
  have : IsIso (ε_ (𝟙_ C) (𝟙_ C)) := by
    change IsIso (ρ_ (𝟙_ C)).hom
    infer_instance
  have : Epi D.ε := ⟨fun {W} f g hfg => (cancel_epi (ε_ (𝟙_ C) (𝟙_ C))).1
    (by simpa [D.ι_ε_assoc] using congrArg (D.ι (𝟙_ C) (𝟙_ C) ≫ ·) hfg)⟩
  have : Epi e := (DrinfeldCenter.forget C).epi_of_epi_map (by exact this)
  have := hasKernels_drinfeldCenter (C := C)
  obtain ⟨ψ, hψ⟩ := SemisimpleAbelian.exists_regular_of_schur
    (fun S : DrinfeldCenter C => Simple S)
    (fun hS hT t ht => have := hS; have := hT; isIso_of_hom_simple ht)
    (fun X => by
      obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := hss.isSemisimpleObject X
      exact SemisimpleAbelian.exists_cover_of_bicone _ b hb φ hS) e
  have hs : ψ ≫ e = 𝟙 _ := (cancel_epi e).1 (by rw [hψ, Category.comp_id])
  refine ⟨(DrinfeldCenter.forget C).map ψ,
    congrArg (fun f => (DrinfeldCenter.forget C).map f) hs, fun U => ?_⟩
  have h₂ := DrinfeldCenter.halfBraiding_comm ψ U
  rw [DrinfeldCenter.halfBraiding_unit, Iso.trans_hom, Iso.symm_hom] at h₂
  exact h₂.trans (Category.assoc _ _ _)

/-- A separable tensor category has an additively presented averaging datum: the coend from a
generator with separable endomorphism algebra, with the central section of its counit. -/
theorem exists_averagingDatum {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalCategory C] (h : IsSeparable k C) :
    ∃ D : AveragingDatum C, D.IsAdditivelyPresented := by
  obtain ⟨ab, hab⟩ := h.2.1.abelian
  subst hab
  obtain ⟨rig⟩ := h.2.1.rigid
  have : PerfectField k := h.1
  have : IsMultifusion k C := h.2.1
  have : MonoidalPreadditive C := h.2.1.monoidalPreadditiveB
  have : MonoidalLinear k C := h.2.1.monoidalLinear
  obtain ⟨g, hg, hsep⟩ := IsFiniteAbelian.exists_separable_generator k C
  obtain ⟨D₀, hD₀⟩ := DinaturalCoend.exists_of_separable_generator (k := k) g gᘁ hg hsep
  obtain ⟨D₁, hD₁⟩ := D₀.exists_centralCoend hD₀ (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    fun U => ⟨ᘁU, ⟨inferInstance⟩⟩
  subst hD₁
  obtain ⟨s, hs, hsβ⟩ := exists_section h D₁
  exact ⟨{ D₁ with s := s, s_ε := hs, s_β := hsβ }, hD₀⟩

end FusionFieldTheory.Separable
