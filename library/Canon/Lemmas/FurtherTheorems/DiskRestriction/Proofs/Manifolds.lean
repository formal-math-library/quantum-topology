/-
Factorization homology of stratified manifolds is left adjoint to restriction to disks.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Proofs.LeftKanExtension
import Canon.Bridge.Proofs.StratifiedFactorization.PushforwardCylinder
import Canon.Lemmas.FurtherTheorems.DiskRestriction.Proofs.Adjunction
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# Restriction of symmetric monoidal functors on `B`-manifolds to disks has a left adjoint

The disks over a `B`-manifold form a small weakly contractible shape, disjoint unions of disks are
disks, and maps to one index lift with cofinal cylinders of disks.  So left Kan extension from
disks is left adjoint to restriction, for functors to a ⊗-presentable `∞`-category.

See more: Ayala–Francis, *A factorization homology primer*, Proposition 8.23; Ayala–Francis–Tanaka,
*Factorization homology of stratified spaces*, §2.

## Main results

* `FurtherTheorems.DiskRestriction.exists_adjunction_algDisk`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet
  InfinityCat Topology BManifold
open InfinityCat.Rectification (IsSmallContractibleShape idPart)

noncomputable section

namespace FurtherTheorems.DiskRestriction

/-- **Factorization homology is left adjoint to restriction to disks.**  The left adjoint is a
section of restriction.  Its values are left Kan extensions from disks, with the colimits over the
disks over each manifold as values. -/
theorem exists_adjunction_algDisk (B : CategoryOfBasics)
    (P : ∀ (X : Type) [TopologicalSpace X], Prop) [IsManifoldProperty P] {V : SSet.{1}}
    (q : V ⟶ NFin.{1}) [hq : IsSymmetricMonoidal q] (κ : Cardinal.{0})
    (hV : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨V, q, inferInstance⟩) :
    ∃ (int : AlgDisk B q P ⟶
        (⟨(FunTensor (mfldTensor.proj B P) q : SSet.{1}), inferInstance⟩ : SSet.QCat.{1}))
      (res : (⟨(FunTensor (mfldTensor.proj B P) q : SSet.{1}), inferInstance⟩ : SSet.QCat.{1}) ⟶
        AlgDisk B q P),
      (∃ adj : InfinityCat.Adjunction int res, adj.unit = fst _ _) ∧
      res.hom ≫ (FunTensor (Disk.proj B P) q).ι =
        (FunTensor (mfldTensor.proj B P) q).ι ≫ (MonoidalClosed.pre (Disk B P).ι).app V ∧
      ∀ A : (AlgDisk B q P).obj _⦋0⦌, ∃ F : mfldTensor B P ⟶ V,
        homVertexEquiv _ V F = (int.hom.app _ A).1 ∧
        IsSymMonFunctor (mfldTensor.proj B P) q F ∧
        (Disk B P).ι ≫ F = AlgDisk.toHom q A ∧
        IsLeftKanExtendedFromDisks B q F ∧
        ∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
          x.1 = F.app _ M.1 ∧ IsDiskColimit M q (AlgDisk.toHom q A) x := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  have : Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) := by
    have : Quasicategory snglrTensorNerve :=
      inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
    have : InnerFibration snglrTensorNerve.proj :=
      innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
    exact quasicategory_fibre _ _
  have hfib := forgetOn_isRightFibration B P
  have : InnerFibration (forgetOn B P) := hfib.innerFibration
  have hD := fullSubcomplex_mem_diskFamilies B P
  have hsplit : ∀ y : (mfldTensor B P) _⦋0⦌, (mfldTensor.proj B P).app _ y = NFin.pt 1 →
      IsSmallContractibleShape.{0}
        (idPart (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) y : SSet.{1}) :=
    fun y hy => by
    let M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌ :=
      ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
    refine IsSmallContractibleShape.of_iso
      (fibreSlicePartIso (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) M hy) ?_
    rw [hD]
    exact isSmallContractibleShape_memberDiskSlice hfib M
  obtain ⟨e, he⟩ : ∃ e : ((mfldTensor B P).fullSubcomplex_o (fun v => v ∈ diskFamilies B P) :
      SSet.{1}) ≅ (Disk B P : SSet.{1}), e.hom ≫ (Disk B P).ι = Subcomplex.ι _ :=
    hD ▸ ⟨Iso.refl _, Category.id_comp _⟩
  obtain ⟨int, res, hadj, hres, hval⟩ := exists_adjunction (q := q)
    (isCoCartesianFibration_mfldTensor B P) (exists_coCartesian_lift_diskFamilies B P)
    (Rectification.isGoodShapes_isSmallContractibleShape hq hV.2.2.2)
    (Rectification.exists_isColimitCylinder_underlying hq hV.2.2.1.1)
    (fun x _ => splitsInto_diskFamilies _ hsplit x) (exists_lift_hasCofinalCylinder B P)
    (j := (Disk B P).ι) e he
    fun a => ⟨(isSymMonFunctor_diskι B P).2 a,
      isCoCartesianEdge_fullSubcomplex_ι_comp _ (diskFamilies B P) a⟩
  refine ⟨int, res, hadj, hres, fun A => ?_⟩
  obtain ⟨F, hF, hFs, hFA, hKan⟩ := hval A
  have hFA' : (Disk B P).ι ≫ F = AlgDisk.toHom q A := (Equiv.eq_symm_apply _).2 hFA
  have hLKE : IsLeftKanExtendedFromDisks B q F := ⟨hFs.1, fun M => by
    obtain ⟨h, x, hh, hx, hcol⟩ := hD ▸ hKan M
    exact ⟨h, x, hh.trans (Category.assoc _ _ _), hx, hcol⟩⟩
  exact ⟨F, hF, hFs, hFA', hLKE, exists_isDiskColimit_of_equivalent hLKE
    (hFA' ▸ AreNaturallyEquivalentOver.refl_of_quasicategory q _)⟩

end FurtherTheorems.DiskRestriction

end
