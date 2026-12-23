/-
Homology theories for the manifolds with a finite good cover and for the manifolds of a class.
-/
import Canon.FactorizationHomology.KanExtension
import Canon.Lemmas.FurtherTheory.GluedHomology.Excisive
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCover
import Canon.Lemmas.FurtherTheory.GluedHomology.IsoTransport

/-!
# Homology theories for manifolds with a finite good cover

The disk algebras `FactorizationHomology.AlgDisk n q` are those formed with the manifolds of any
class.  For a class that contains the manifolds with a finite good cover, left Kan extensions from
disks restrict to left Kan extensions from disks on these manifolds.  For the class that consists of
them, the ∞-category of homology theories `FactorizationHomology.HomologyTheory n q` is that of the
symmetric monoidal functors on the manifolds of the class that satisfy ⊗-excision.

## Main definitions and results

* `FurtherTheory.GluedHomology.goodCoverAlgIso P q`: the isomorphism of the ∞-categories of disk
  algebras.
* `FurtherTheory.GluedHomology.isLeftKanExtendedAt_goodCoverIncl_comp_iff`,
  `FurtherTheory.GluedHomology.leftKanExtendedFromDisks_goodCoverIncl_comp`,
  `FurtherTheory.GluedHomology.isFactorizationHomology_goodCoverIncl_comp`
* `FurtherTheory.GluedHomology.isExcisive_goodCoverIncl_comp_iff`
* `FurtherTheory.GluedHomology.goodCoverTheoryIso q h h'`: the isomorphism of the ∞-categories of
  homology theories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

variable (P q) in
/-- The disk algebras formed with the manifolds of any class are the disk algebras formed with the
manifolds that have a finite good cover. -/
def goodCoverAlgIso [IsSymmetricMonoidal q] :
    (FunTensor ((DiskOp P).ι ≫ MfldOp.proj P) q : SSet.{u + 1}) ≅
      (FactorizationHomology.AlgDisk n q).obj :=
  funTensorIso q (goodCoverDiskIso P) (goodCoverDiskIso_hom_comp_proj P)

/-- The functor of a disk algebra is restricted along the isomorphism of disks. -/
theorem toHom_goodCoverAlgIso [IsSymmetricMonoidal q]
    (A : (FunTensor ((DiskOp P).ι ≫ MfldOp.proj P) q : SSet.{u + 1}) _⦋0⦌) :
    FactorizationHomology.AlgDisk.toHom n q ((goodCoverAlgIso P q).hom.app _ A) =
      (goodCoverDiskIso P).hom ≫ (homVertexEquiv _ V).symm A.1 :=
  homVertexEquiv_symm_funTensorIso q (goodCoverDiskIso P) (goodCoverDiskIso_hom_comp_proj P) A

/-- A left Kan extension of a disk algebra is its factorization homology. -/
theorem isFactorizationHomology_of_isLeftKanExtendedAt [IsSymmetricMonoidal q]
    {A : (FactorizationHomology.AlgDisk.{u} n q).obj _⦋0⦌}
    {F : FactorizationHomology.MfldOp.{u} n ⟶ V} {M : FactorizationHomology.Mfld.{u} n}
    (hA : (FactorizationHomology.DiskOp n).ι ≫ F = FactorizationHomology.AlgDisk.toHom n q A)
    (hF : IsLeftKanExtendedAt q (FactorizationHomology.MfldOp.proj n)
      (FactorizationHomology.DiskOp n) F
      (FactorizationHomology.IsFactorizationHomology.mfldVertex n M)) :
    FactorizationHomology.IsFactorizationHomology n q A M F := by
  obtain ⟨k, x, hk, hx, hc⟩ := hF
  refine ⟨k, x, (congrArg (ι₀ ≫ ·) hk).trans ?_, hx, hc⟩
  rw [← hA]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (underlying _).ι ≫ F)
    (ι₀_subcomplexOverCocone _ (FactorizationHomology.DiskOp n) _))

/-- The full parts on corresponding vertices of isomorphic simplicial sets are isomorphic. -/
def fullSubcomplexIso {X Y : SSet.{u}} (e : X ≅ Y) {A : Set (X _⦋0⦌)} {B : Set (Y _⦋0⦌)}
    (hAB : ∀ x, e.hom.app _ x ∈ B ↔ x ∈ A) :
    (InfinityCat.fullSubcomplex X A : SSet.{u}) ≅ (InfinityCat.fullSubcomplex Y B : SSet.{u}) :=
  have h : InfinityCat.fullSubcomplex X A = (InfinityCat.fullSubcomplex Y B).preimage e.hom :=
    Subfunctor.ext (funext fun _ => Set.ext fun x => forall_congr' fun v => (hAB _).symm.trans
      (iff_of_eq (congrArg (· ∈ B) (NatTrans.naturality_apply e.hom v.op x))))
  Subcomplex.eqToIso h ≪≫ preimageIso e.hom _ fun {d y} _ =>
    ((isIso_iff_bijective (e.hom.app d)).1 inferInstance).2 y

variable (h : ∀ (M : Type u) [TopologicalSpace M], IsFinitaryManifold n M → P.Mem M)

/-- **Left Kan extensions from disks do not depend on the class of manifolds**: at a manifold with a
finite good cover, a functor on the manifolds of a class that contains these manifolds is a left Kan
extension from disks exactly when its restriction to them is one. -/
theorem isLeftKanExtendedAt_goodCoverIncl_comp_iff {F : MfldOp P ⟶ V}
    (M : FactorizationHomology.Mfld.{u} n) :
    IsLeftKanExtendedAt q (FactorizationHomology.MfldOp.proj n) (FactorizationHomology.DiskOp n)
        (goodCoverIncl h ≫ F) (FactorizationHomology.IsFactorizationHomology.mfldVertex n M) ↔
      IsLeftKanExtendedAt q (MfldOp.proj P) (DiskOp P) F (mfldVertex ((ofGoodCover h).obj M)) := by
  have hD : FactorizationHomology.DiskOp n = (DiskOp P).preimage (goodCoverIncl h) := rfl
  refine isLeftKanExtendedAt_comp_iff (goodCoverIncl h) (goodCoverIncl_comp_proj h)
    (fun d τ hτ => mem_range_goodCoverIncl h τ fun v => ?_) hD
    (fun x hx => mem_range_goodCoverIncl h x fun v i =>
      isFinitaryManifold_of_homeomorph_fin_prod (hx v i).choose_spec.some) ?_
  · obtain ⟨w, hw⟩ := hτ v
    rw [← hw]
    exact fun i => ((FactorizationHomology.MfldOp.family w).2 i).2
  · exact Subtype.ext (congrArg (fun φ : nerve (FactorizationHomology.Mfld.{u} n) ⟶ _ =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm M)) (ofNerve_comp_goodCoverIncl h))

/-- A functor over the nerve of pointed finite sets that is a left Kan extension from disks
restricts to a left Kan extension from disks on the manifolds with a finite good cover. -/
theorem leftKanExtendedFromDisks_goodCoverIncl_comp [IsSymmetricMonoidal q] {F : MfldOp P ⟶ V}
    (hq : F ≫ q = MfldOp.proj P)
    (hF : ∀ M : Mfld P, IsLeftKanExtendedAt q (MfldOp.proj P) (DiskOp P) F (mfldVertex M)) :
    FactorizationHomology.LeftKanExtendedFromDisks n q (goodCoverIncl h ≫ F) :=
  ⟨by rw [Category.assoc, hq, goodCoverIncl_comp_proj],
    fun M => (isLeftKanExtendedAt_goodCoverIncl_comp_iff h M).2 (hF _)⟩

/-- A left Kan extension of a disk algebra to the manifolds of a class is its factorization homology
at every manifold with a finite good cover. -/
theorem isFactorizationHomology_goodCoverIncl_comp [IsSymmetricMonoidal q]
    {A : (FunTensor ((DiskOp P).ι ≫ MfldOp.proj P) q : SSet.{u + 1}) _⦋0⦌} {F : MfldOp P ⟶ V}
    (hA : (DiskOp P).ι ≫ F = (homVertexEquiv _ V).symm A.1)
    (hF : ∀ M : Mfld P, IsLeftKanExtendedAt q (MfldOp.proj P) (DiskOp P) F (mfldVertex M))
    (M : FactorizationHomology.Mfld.{u} n) :
    FactorizationHomology.IsFactorizationHomology n q ((goodCoverAlgIso P q).hom.app _ A) M
      (goodCoverIncl h ≫ F) := by
  refine isFactorizationHomology_of_isLeftKanExtendedAt ?_
    ((isLeftKanExtendedAt_goodCoverIncl_comp_iff h M).2 (hF _))
  rw [toHom_goodCoverAlgIso, ← hA, ← Category.assoc, ι_comp_goodCoverIncl, Category.assoc]

variable (h' : ∀ (M : Type u) [TopologicalSpace M], P.Mem M → IsFinitaryManifold n M)

include h'

/-- A functor satisfies ⊗-excision on the manifolds of a class that consists of the manifolds with
a finite good cover exactly when it does so on the latter. -/
theorem isExcisive_goodCoverIncl_comp_iff [IsSymmetricMonoidal q] {F : MfldOp P ⟶ V} :
    FactorizationHomology.IsExcisive n q (goodCoverIncl h ≫ F) ↔ IsExcisive P q F := by
  have := isIso_goodCoverIncl h h'
  refine and_congr (isSymMonFunctor_iso_comp_iff (asIso (goodCoverIncl h))
    (goodCoverIncl_comp_proj h)) ?_
  obtain ⟨A, _, _, _, _, _⟩ := P
  obtain rfl : @A = @IsFinitaryManifold.{u} n :=
    funext fun M => funext fun i => propext ⟨@h' M i, @h M i⟩
  refine forall_congr' fun M => forall_congr' fun f => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => exists_congr fun k => exists_congr fun x =>
    and_congr_left' ?_
  have e : nerveCocone (FactorizationHomology.IsExcisive.preimageCocone n f) ≫
      FactorizationHomology.MfldOp.ofNerve n ≫ goodCoverIncl h ≫ F =
      nerveCocone (FactorizationHomology.IsExcisive.preimageCocone n f) ≫
        nerveMap (ofGoodCover h) ≫ MfldOp.ofNerve _ ≫ F := by
    rw [← Category.assoc (FactorizationHomology.MfldOp.ofNerve n), ofNerve_comp_goodCoverIncl,
      Category.assoc]
  exact (congrArg (k ≫ (underlying q).ι = ·) e).to_iff

variable (q) in
/-- The homology theories for the manifolds of a class that consists of the manifolds with a finite
good cover are the homology theories for the latter, by restriction along the isomorphism. -/
def goodCoverTheoryIso [IsSymmetricMonoidal q] :
    (InfinityCat.fullSubcomplex (FunTensor (MfldOp.proj P) q : SSet.{u + 1})
        {F | IsExcisive P q ((homVertexEquiv (MfldOp P) V).symm F.1)} : SSet.{u + 1}) ≅
      (FactorizationHomology.HomologyTheory n q).obj :=
  have := isIso_goodCoverIncl h h'
  fullSubcomplexIso (funTensorIso q (asIso (goodCoverIncl h)) (goodCoverIncl_comp_proj h)) fun F =>
    (iff_of_eq (congrArg (FactorizationHomology.IsExcisive n q) (homVertexEquiv_symm_funTensorIso q
      (asIso (goodCoverIncl h)) (goodCoverIncl_comp_proj h) F))).trans
        (isExcisive_goodCoverIncl_comp_iff h h')

/-- The functor of a homology theory is restricted along the isomorphism. -/
theorem toHom_goodCoverTheoryIso [IsSymmetricMonoidal q]
    (F : (InfinityCat.fullSubcomplex (FunTensor (MfldOp.proj P) q : SSet.{u + 1})
      {F | IsExcisive P q ((homVertexEquiv (MfldOp P) V).symm F.1)} : SSet.{u + 1}) _⦋0⦌) :
    FactorizationHomology.HomologyTheory.toHom n q ((goodCoverTheoryIso q h h').hom.app _ F) =
      goodCoverIncl h ≫ (homVertexEquiv (MfldOp P) V).symm F.1.1 :=
  have := isIso_goodCoverIncl h h'
  homVertexEquiv_symm_funTensorIso q (asIso (goodCoverIncl h)) (goodCoverIncl_comp_proj h) F.1

end FurtherTheory.GluedHomology

end
