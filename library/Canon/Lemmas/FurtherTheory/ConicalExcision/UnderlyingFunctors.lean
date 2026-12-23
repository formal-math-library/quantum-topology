/-
The functors that underlie algebras over disks and homology theories.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.Lemmas.InfinityCat.FunTensorEquivalent

/-!
# The functors that underlie algebras and homology theories

The objects of the `∞`-category of `Disk(B)`-algebras are the symmetric monoidal functors on disks,
and those of the `∞`-category of homology theories are the ⊗-excisive continuous functors on
`B`-manifolds.

## Main results

* `BManifold.AlgDisk.existsUnique_toHom_eq_iff`
* `BManifold.HomologyTheory.existsUnique_toHom_eq_iff`
-/

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}}
  {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]

/-- **The algebras are the symmetric monoidal functors on disks**: a functor on disks underlies
exactly one algebra when it is symmetric monoidal, and none otherwise. -/
theorem AlgDisk.existsUnique_toHom_eq_iff {A : (Disk B P : SSet.{1}) ⟶ V} :
    (∃! a : (AlgDisk B q P).obj _⦋0⦌, AlgDisk.toHom q a = A) ↔
      IsSymMonFunctor (Disk.proj B P) q A := by
  refine ⟨fun ⟨a, ha, _⟩ => ha ▸ (vertex_mem_fullSubcomplex_iff _).1 a.2.2, fun h =>
    ⟨⟨_, homVertexEquiv_mem_funTensor h⟩, Equiv.symm_apply_apply _ _, fun a ha =>
      Subtype.ext ((Equiv.symm_apply_eq _).1 ha)⟩⟩

/-- **The homology theories are the ⊗-excisive continuous functors**: a functor on `B`-manifolds
underlies exactly one homology theory when it is ⊗-excisive, and so symmetric monoidal, and
continuous, and none otherwise. -/
theorem HomologyTheory.existsUnique_toHom_eq_iff {F : mfldTensor B P ⟶ V} :
    (∃! H : (HomologyTheory B q P).obj _⦋0⦌, HomologyTheory.toHom q H = F) ↔
      IsExcisive B q F ∧ IsContinuous B q F := by
  refine ⟨fun ⟨H, hH, _⟩ => hH ▸ (vertex_mem_fullSubcomplex_iff _).1 H.2, fun h => ?_⟩
  refine ⟨⟨⟨_, homVertexEquiv_mem_funTensor h.1.1⟩, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩,
    Equiv.symm_apply_apply _ _, fun a ha =>
      Subtype.ext (Subtype.ext ((Equiv.symm_apply_eq _).1 ha))⟩
  change IsExcisive B q ((homVertexEquiv _ V).symm (homVertexEquiv _ V F)) ∧
    IsContinuous B q ((homVertexEquiv _ V).symm (homVertexEquiv _ V F))
  rwa [Equiv.symm_apply_apply]

end BManifold
