import Canon.HomologyTheories.Proofs.Descent.OrderCocone
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.DiscFinality
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.SlimCocone

/-!
# Left Kan extensions from disks have descent along disks

A functor on the manifolds of a class that is left Kan extended from disks takes at a manifold,
and at each of its open subsets in the class, the value that is the colimit over the disks in the
members of any family of open subsets with a member around each finite set of points.

## Main results

* `FurtherTheory.GluedHomology.hasDiskDescent_of_isExtendedFrom`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

open CategoryTheory MonoidalCategory Simplicial InfinityCat
open HomologyTheories (objectVertex orderSlim_sliceMap_slimCocone
  isColimitCylinder_fullSlice_of_isIso)
open InfinityCat.altSliceOver (slimCocone ι₁_slimCocone)

universe u

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  [IsSymmetricMonoidal q] {F : MfldOp P ⟶ V}

/-- **Descent along disks.** The map of underlying ∞-categories of a functor that is left Kan
extended from disks has descent along disks at every manifold of the class. -/
theorem hasDiskDescent_of_isExtendedFrom
    (h : IsExtendedFrom (MfldOp.proj P) q (IsDiskVertex P) F) (M : Mfld P) :
    HasDiskDescent (underlyingMap F h.1) M := by
  intro a 𝒰 hle hcover
  have := quasicategory_fibre q (NFin.pt.{u + 1} 1)
  let θ := nerveToUnderlying P
  have : IsIso θ := InfinityCat.OperadicNerve.isIso_toUnderlying _ _
  let G := underlyingMap F h.1
  let x := objectVertex ((opensCat M).obj a)
  have hv : θ.app _ x = mfldVertex (opensMfld a) := nerveToUnderlying_vertex (opensMfld a)
  have hs : SSet.IsColimitCylinder (((disksPart P).preimage
      (SSet.overVertex.forget (θ.app _ x))).ι ▷ Δ[1] ≫ slimCocone _ ≫ G)
      (G.app _ (θ.app _ x)) := by
    rw [hv]
    exact isColimitCylinder_slimCocone_disksPart h (opensMfld a)
  have hκ : SSet.ι₁ ≫ SSet.overVertex.sliceMap θ x ▷ Δ[1] ≫ slimCocone _ ≫ G =
      SSet.const (G.app _ (θ.app _ x)) := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% (ι₁_slimCocone (θ.app _ x)), SSet.const_comp,
      SSet.comp_const]
  have h := isColimitCylinder_orderSlim_diskOpensIn a 𝒰 hle hcover hκ
    (isColimitCylinder_fullSlice_of_isIso θ (preimage_disksPart P) x hs)
  dsimp only [x, Functor.comp_obj] at h
  rw [reassoc_of% (orderSlim_sliceMap_slimCocone (opensCat M) a
    (SSet.partIncl (diskOpensIn 𝒰)) (fun b => diskOpensIn_le hle b.1 b.2) θ (opensMap M)
    fun _ c => nerveToUnderlying_opens M c)] at h
  have he : (opensMap M).app _ (SSet.elementVertex a) = θ.app _ x :=
    (opensMap_app M a).trans hv.symm
  exact (congrArg (G.app _) he).symm ▸ h

end FurtherTheory.GluedHomology
