/-
Manifolds glued from disks and manifolds with a finite good cover.
-/
import Canon.FactorizationHomology.GluedHomology
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCoverTheories
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.LowDimension

/-!
# Manifolds glued from disks and manifolds with a finite good cover

The disks among the manifolds glued from disks are those among the manifolds with a finite good
cover, so that the disk algebras formed with them are the same in every dimension.  In the
dimensions zero and one the two kinds of manifolds agree, and so do ⊗-excision, homology theories
and factorization homology for them.

## Main definitions and results

* `FurtherTheory.gluedDiskIso n`: the isomorphism of the ∞-categories of disks
  `FactorizationHomology.DiskOp n` and `FurtherTheory.GluedDiskOp n`.
* `FurtherTheory.gluedAlgDiskIso n q`: the isomorphism of the ∞-categories of disk algebras.
* `FurtherTheory.gluedMfldIso hn`: the isomorphism of the ∞-categories of manifolds
  `FactorizationHomology.MfldOp n` and `FurtherTheory.GluedMfldOp n` for `n ≤ 1`.
* `FurtherTheory.isExcisive_comp_iff_isGluedExcisive`, `FurtherTheory.gluedHomologyTheoryIso`,
  `FurtherTheory.IsGluedFactorizationHomology.isFactorizationHomology`,
  `FurtherTheory.IsGluedFactorizationHomology.leftKanExtendedFromDisks`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-! ### Disks -/

variable (n) in
/-- The disks among the manifolds with a finite good cover are the disks among the manifolds glued
from disks. -/
def gluedDiskIso : (DiskOp.{u} n : SSet.{u + 1}) ≅ (GluedDiskOp.{u} n : SSet.{u + 1}) :=
  GluedHomology.goodCoverDiskIso (gluedClass n)

/-- The isomorphism of disks is over the nerve of pointed finite sets. -/
theorem gluedDiskIso_hom_comp :
    (gluedDiskIso.{u} n).hom ≫ (GluedDiskOp n).ι ≫ (GluedMfldOp n).2 =
      (DiskOp n).ι ≫ MfldOp.proj n :=
  GluedHomology.goodCoverDiskIso_hom_comp_proj (gluedClass n)

variable (n q) in
/-- The disk algebras formed with the manifolds glued from disks are the disk algebras formed with
the manifolds that have a finite good cover. -/
def gluedAlgDiskIso [IsSymmetricMonoidal q] : (GluedAlgDisk n q).obj ≅ (AlgDisk n q).obj :=
  GluedHomology.goodCoverAlgIso (gluedClass n) q

/-- The functor of a disk algebra is restricted along the isomorphism of disks. -/
theorem toHom_gluedAlgDiskIso [IsSymmetricMonoidal q] (A : (GluedAlgDisk n q).obj _⦋0⦌) :
    AlgDisk.toHom n q ((gluedAlgDiskIso n q).hom.app _ A) =
      (gluedDiskIso n).hom ≫ GluedAlgDisk.toHom n q A :=
  GluedHomology.toHom_goodCoverAlgIso (P := gluedClass n) A

/-! ### Manifolds -/

/-- In the dimensions zero and one the manifolds glued from disks are the manifolds with a finite
good cover. -/
theorem isGluedManifold_iff_isFinitaryManifold (hn : n ≤ 1) (M : Type u) [TopologicalSpace M] :
    IsGluedManifold n M ↔ IsFinitaryManifold n M := by
  have hP := isGluedClass_isGluedManifold.{u} n
  interval_cases n
  exacts [hP.iff_isFinitaryManifold_zero, hP.iff_isFinitaryManifold_one]

variable (hn : n ≤ 1)

/-- In the dimensions zero and one the symmetric monoidal ∞-category of manifolds with a finite good
cover is that of manifolds glued from disks. -/
def gluedMfldIso : MfldOp.{u} n ≅ (GluedMfldOp.{u} n).1 :=
  @asIso _ _ _ _ (GluedHomology.goodCoverIncl (P := gluedClass n) fun M _ =>
      (isGluedManifold_iff_isFinitaryManifold hn M).2)
    (GluedHomology.isIso_goodCoverIncl _ fun M _ => (isGluedManifold_iff_isFinitaryManifold hn M).1)

/-- The isomorphism is over the nerve of pointed finite sets. -/
theorem gluedMfldIso_hom_comp : (gluedMfldIso.{u} hn).hom ≫ (GluedMfldOp n).2 = MfldOp.proj n :=
  GluedHomology.goodCoverIncl_comp_proj (P := gluedClass n) _

/-- The isomorphism keeps the members of the family at a vertex. -/
theorem family_gluedMfldIso_hom_app (v : (MfldOp.{u} n) _⦋0⦌) :
    OperadicNerve.family ((gluedMfldIso hn).hom.app _ v) =
      ⟨(MfldOp.family v).1, fun i => ⟨((MfldOp.family v).2 i).1,
        (isGluedManifold_iff_isFinitaryManifold hn _).2 ((MfldOp.family v).2 i).2⟩⟩ :=
  rfl

/-- On the disks the isomorphism is that of the disks. -/
theorem ι_comp_gluedMfldIso_hom :
    (DiskOp.{u} n).ι ≫ (gluedMfldIso hn).hom = (gluedDiskIso n).hom ≫ (GluedDiskOp n).ι :=
  GluedHomology.ι_comp_goodCoverIncl (P := gluedClass n) _

variable [IsSymmetricMonoidal q]

/-- In the dimensions zero and one a functor satisfies ⊗-excision on the manifolds glued from disks
exactly when it does so on the manifolds with a finite good cover. -/
theorem isExcisive_comp_iff_isGluedExcisive {F : (GluedMfldOp.{u} n).1 ⟶ V} :
    IsExcisive n q ((gluedMfldIso hn).hom ≫ F) ↔ IsGluedExcisive n q F :=
  GluedHomology.isExcisive_goodCoverIncl_comp_iff (P := gluedClass n) _
    fun M _ => (isGluedManifold_iff_isFinitaryManifold hn M).1

variable (q) in
/-- In the dimensions zero and one the homology theories for the manifolds glued from disks are the
homology theories for the manifolds with a finite good cover. -/
def gluedHomologyTheoryIso : (GluedHomologyTheory n q).obj ≅ (HomologyTheory n q).obj :=
  GluedHomology.goodCoverTheoryIso (P := gluedClass n) q
    (fun M _ => (isGluedManifold_iff_isFinitaryManifold hn M).2)
    fun M _ => (isGluedManifold_iff_isFinitaryManifold hn M).1

/-- The functor of a homology theory is restricted along the isomorphism of manifolds. -/
theorem toHom_gluedHomologyTheoryIso (F : (GluedHomologyTheory n q).obj _⦋0⦌) :
    HomologyTheory.toHom n q ((gluedHomologyTheoryIso q hn).hom.app _ F) =
      (gluedMfldIso hn).hom ≫ GluedHomologyTheory.toHom n q F :=
  GluedHomology.toHom_goodCoverTheoryIso (P := gluedClass n) _ _ F

/-- In the dimensions zero and one factorization homology for the manifolds glued from disks is
factorization homology for the manifolds with a finite good cover. -/
theorem IsGluedFactorizationHomology.isFactorizationHomology {A : (GluedAlgDisk n q).obj _⦋0⦌}
    {F : (GluedMfldOp.{u} n).1 ⟶ V} (hF : IsGluedFactorizationHomology n q A F) (M : Mfld.{u} n) :
    IsFactorizationHomology n q ((gluedAlgDiskIso n q).hom.app _ A) M ((gluedMfldIso hn).hom ≫ F) :=
  GluedHomology.isFactorizationHomology_goodCoverIncl_comp (P := gluedClass n) _ hF.1.2 hF.2 M

/-- In the dimensions zero and one factorization homology for the manifolds glued from disks is a
left Kan extension from disks on the manifolds with a finite good cover. -/
theorem IsGluedFactorizationHomology.leftKanExtendedFromDisks {A : (GluedAlgDisk n q).obj _⦋0⦌}
    {F : (GluedMfldOp.{u} n).1 ⟶ V} (hF : IsGluedFactorizationHomology n q A F) :
    LeftKanExtendedFromDisks n q ((gluedMfldIso hn).hom ≫ F) :=
  GluedHomology.leftKanExtendedFromDisks_goodCoverIncl_comp (P := gluedClass n) _ hF.1.1.1 hF.2

end FurtherTheory

end
