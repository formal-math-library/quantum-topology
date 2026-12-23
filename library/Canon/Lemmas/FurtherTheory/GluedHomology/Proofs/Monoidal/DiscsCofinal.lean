import Canon.HomologyTheories.Proofs.Monoidal.DiscChains
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Model.DiskVertex
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Monoidal.DiscFinal
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Monoidal.PushDiscs

/-!
# Cofinal families of open disks

The open disks of a manifold are cofinal in the disks over it in `MfldOp P`, as they are in the
coherent nerve of manifolds.  An ordered set of families of open disks in the members of a family
is a cofinal diagram as soon as it is cofinal in the product of the ordered sets of the open disks
of the members.

See more: Lurie, *Higher algebra*, the proof of Theorem 5.5.2.5.

## Main results

* `FurtherTheory.GluedHomology.isCofinal_discsChainsMap`
* `FurtherTheory.GluedHomology.isCofinalDiagram_discsFamilyDiagram`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat InfinityCat.OperadicNerve
open HomologyTheories

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- The open disks of a manifold, as disks over it in `MfldOp P`. -/
def discsChainsMap (M : Mfld P) :
    nerve (DiscOpens M) ⟶
      (OperadPart.memberSlice (U := Mfld.forget P) (hC := Mfld.continuous_comp)
        Mfld.IsDiskUnion M : SSet.{u + 1}) :=
  OperadPart.chainsMap (fun _ _ f => Mfld.injective_forget_map f) Mfld.IsDiskUnion
    (discsFunctor M) fun V => exists_homeomorph_discMfld V

/-- **The open disks of a manifold are cofinal in the disks over it.** -/
theorem isCofinal_discsChainsMap (M : Mfld P) : SSet.IsCofinal (discsChainsMap M) :=
  OperadPart.isCofinal_chainsMap_of_orderSlim (fun _ _ f ↦ Mfld.injective_forget_map f)
    Mfld.IsDiskUnion (discsFunctor M) (fun V : DiscOpens M ↦ exists_homeomorph_discMfld V)
    (discsSlice_ι M) (isCofinal_discsSlice M)

/-- Ordered families of open disks in the members of a family form a cofinal diagram when the
ordered set is cofinal in the product of the ordered sets of the open disks of the members. -/
theorem isCofinalDiagram_discsFamilyDiagram (X : Fam (Mfld.forget P) Mfld.continuous_comp)
    {T : Type (u + 1)} [Preorder T] (φ : ∀ i, T →o DiscOpens (X.2 i))
    (hφ : SSet.IsCofinal (Pi.lift fun i => CategoryTheory.nerveMap (φ i).monotone.functor)) :
    IsCofinalDiagram (IsDiskVertex P) (discsFamilyDiagram X φ) :=
  ⟨fun t i => exists_homeomorph_discMfld (φ i t),
    OperadPart.familyChainsMap (fun _ _ f => Mfld.injective_forget_map f) Mfld.IsDiskUnion
      (fun i => discsDiagram (X.2 i) (φ i)) (fun i t => exists_homeomorph_discMfld (φ i t)),
    OperadPart.isCofinal_familyChainsMap_reindex (fun _ _ f => Mfld.injective_forget_map f)
      Mfld.IsDiskUnion (fun i => discsFunctor (X.2 i))
      (fun _ V => exists_homeomorph_discMfld V) φ (rightAnodyne_fibre_diskSlice P _)
      (fun i => isCofinal_discsChainsMap (X.2 i)) hφ,
    fun _ _ => rfl⟩

end FurtherTheory.GluedHomology
