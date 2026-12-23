import Canon.FactorizationHomology.GluedHomology
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCoverTheories
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class
import Canon.Lemmas.InfinityCat.FunTensorEquivalent

/-!
# The disk algebras are the symmetric monoidal functors on disks

The objects of the `∞`-category of disk algebras `FurtherTheory.GluedAlgDisk n q` are the symmetric
monoidal functors from the finite disjoint unions of copies of `ℝ^n` to `V`, and it is the
`∞`-category of the disk algebras that are formed with the manifolds with finite good covers.

## Main results

* `FurtherTheory.GluedAlgDisk.existsUnique_toHom_eq_iff`
* `FurtherTheory.GluedAlgDisk.exists_iso_algDisk`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology

namespace FurtherTheory.GluedAlgDisk

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- **The disk algebras are the symmetric monoidal functors on disks**: a functor on disks underlies
exactly one disk algebra when it is symmetric monoidal, and none otherwise. -/
theorem existsUnique_toHom_eq_iff {F : (GluedDiskOp.{u} n : SSet.{u + 1}) ⟶ V} :
    (∃! A : (GluedAlgDisk n q).obj _⦋0⦌, toHom n q A = F) ↔
      IsSymMonFunctor ((GluedDiskOp n).ι ≫ (GluedMfldOp n).2) q F :=
  ⟨fun ⟨A, hA, _⟩ => hA ▸ (vertex_mem_fullSubcomplex_iff _).1 A.2.2, fun h =>
    ⟨⟨_, homVertexEquiv_mem_funTensor h⟩, Equiv.symm_apply_apply _ _, fun _ hA =>
      Subtype.ext ((Equiv.symm_apply_eq _).1 hA)⟩⟩

variable (n q) in
/-- **The disk algebras do not depend on the manifolds that surround the disks**: the disks among
the manifolds glued from disks are those among the manifolds with finite good covers, and the
`∞`-categories of disk algebras formed with the two are isomorphic, by restriction. -/
theorem exists_iso_algDisk :
    ∃ (e : (DiskOp.{u} n : SSet.{u + 1}) ≅ (GluedDiskOp.{u} n : SSet.{u + 1}))
      (φ : (GluedAlgDisk n q).obj ≅ (AlgDisk n q).obj),
      e.hom ≫ (GluedDiskOp n).ι ≫ (GluedMfldOp n).2 = (DiskOp n).ι ≫ MfldOp.proj n ∧
        ∀ A, AlgDisk.toHom n q (φ.hom.app _ A) = e.hom ≫ toHom n q A :=
  ⟨GluedHomology.goodCoverDiskIso (gluedClass n), GluedHomology.goodCoverAlgIso (gluedClass n) q,
    GluedHomology.goodCoverDiskIso_hom_comp_proj (gluedClass n),
    GluedHomology.toHom_goodCoverAlgIso (P := gluedClass n)⟩

end FurtherTheory.GluedAlgDisk
