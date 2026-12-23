/-
Kernel modules of cohomology classes and Carlson's modules.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.ClassKernel
import Canon.Published3.Cohomology.CarlsonModule.Witnesses.KernelModule
import Canon.Published3.Cohomology.ClassTensor

/-!
# Kernel modules of cohomology classes

The proof that the cohomology of certain Hopf algebras is finitely generated tensors the classes of
the trivial module with a module, uses syzygies of the trivial module, and splits off the kernel
module of a class of even degree.  The first two are the official notions.  The kernel module is the
official Carlson module plus a projective module, because the syzygies are not minimal.

## Main results

* `Published3.Links.ClassKernel.classTensor_eq`
* `Published3.Links.ClassKernel.isSyzygyClass_iff`
* `Published3.Links.ClassKernel.isClassKernel_iff`
-/

open CategoryTheory Abelian Limits Bialgebra GarsideBaxter
open scoped ModuleCat

universe u

noncomputable section

namespace Published3.Links.ClassKernel

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The tensor product of a class with a module is the official one. -/
theorem classTensor_eq {Ω : ModuleCat.{u} H} {d : ℕ} (e : Ext (trivialModule k H) Ω d)
    (V : ModuleCat.{u} H) : FiniteGeneration.classTensor e V = classTensor V Ω d e :=
  rfl

/-- The syzygy classes of the trivial module are the official ones. -/
theorem isSyzygyClass_iff {Ω : ModuleCat.{u} H} {d : ℕ} (e : Ext (trivialModule k H) Ω d) :
    FiniteGeneration.IsSyzygyClass k H e ↔ IsSyzygyClass k e := by
  constructor <;> intro h
  · induction h with
    | of_iso e => exact .iso e
    | comp_extClass hS hP hfin _ ih => exact .splice hS ih hP hfin
  · induction h with
    | iso e => exact .of_iso e
    | splice hS _ hP hfin ih => exact .comp_extClass hS hP hfin ih

/-- The kernel modules of a class of even degree are the kernels of the surjective maps out of
syzygies that represent it. -/
theorem isClassKernel_iff_kernel (ψ : FiniteGeneration.EvenClass k H) (L : ModuleCat.{u} H) :
    FiniteGeneration.IsClassKernel ψ L ↔
      ∃ (Ω : ModuleCat.{u} H) (ω : Ext (trivialModule k H) Ω ψ.degree) (f : Ω ⟶ trivialModule k H),
        IsSyzygyClass k ω ∧ Epi f ∧ ω.comp (Ext.mk₀ f) (add_zero _) = ψ.cls ∧
          Nonempty (L ≅ kernel f) := by
  constructor
  · rintro ⟨Ω, i, f, w, hS, e, he, hψ⟩
    exact ⟨Ω, e, f, (isSyzygyClass_iff e).1 he, hS.epi_g, hψ,
      ⟨hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)⟩⟩
  · rintro ⟨Ω, e, f, he, hf, hψ, ⟨φ⟩⟩
    exact ⟨Ω, _, f, _, SyzygySanity.shortExact_of_iso_kernel f φ, e, (isSyzygyClass_iff e).2 he, hψ⟩

/-- **The kernel modules** of a class of positive even degree are the sums of its Carlson module and
a projective module. -/
theorem isClassKernel_iff [Module.Finite k H] (ψ : FiniteGeneration.EvenClass k H)
    (hψ : 0 < ψ.degree) (L : ModuleCat.{u} H) :
    FiniteGeneration.IsClassKernel ψ L ↔
      ∃ L' Q : ModuleCat.{u} H, IsCarlsonModule ψ.cls L' ∧ Projective Q ∧ Module.Finite k Q ∧
        Nonempty (L ≅ L' ⊞ Q) := by
  rw [isClassKernel_iff_kernel]
  obtain ⟨_ | d, hd, c⟩ := ψ
  · exact absurd hψ (lt_irrefl 0)
  · exact KernelModule.exists_kernel_iff

end Published3.Links.ClassKernel
