import Canon.HomologyTheories.Proofs.Small.SmallSifted
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Small.SmallSlices

/-!
# Small sifted parts of the disks over a family of manifolds

When the disks over every manifold of a class are sifted, the disks over a family contain a small
sifted simplicial set by a right anodyne map.  So a symmetric monoidal ∞-category compatible with
small sifted colimits has colimits of the diagrams on these disks.

## Main results

* `FurtherTheory.GluedHomology.exists_small_sifted_diskSlice`
-/

universe u

open CategoryTheory Simplicial Limits InfinityCat InfinityCat.OperadicNerve HomologyTheories
open Canon.RelativeExtension (slice)

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- If the disks over every manifold are sifted, the disks over a family of manifolds have a small
sifted part with right anodyne inclusion. -/
theorem exists_small_sifted_diskSlice
    (hS : ∀ M : Mfld P, SSet.IsSifted_o (memberSlice M : SSet.{u + 1})) (x : (MfldOp P) _⦋0⦌) :
    ∃ (K : SSet.{u + 1}) (i : K ⟶ (slice (IsDiskVertex P) x : SSet.{u + 1})),
      (∀ m, Small.{u} (K.obj m)) ∧ InfinityCat.IsSifted K ∧ SSet.IsSifted_o K ∧
        SSet.rightAnodyne i := by
  obtain ⟨K, i, hsmall, hK, hK', hi⟩ := exists_small_sifted_rightAnodyne_pi
    (fun j : Fin (family x).1 => (memberSlice ((family x).2 j) : SSet.{u + 1}))
    (fun j => hS _) (fun j => exists_small_retract_memberSlice _)
  obtain ⟨e⟩ := nonempty_disksFibreIso x
  exact ⟨K, i ≫ e.hom ≫ (fibre (slicePart (MfldOp.proj P) x (IsDiskVertex P))
    (SSet.overVertex.idVertex ((MfldOp.proj P).app _ x))).ι, hsmall, hK, hK',
    SSet.rightAnodyne.comp_mem _ _ hi (SSet.rightAnodyne.comp_mem _ _
      (SSet.rightAnodyne.of_isIso _) (rightAnodyne_fibre_diskSlice P x))⟩

end FurtherTheory.GluedHomology
