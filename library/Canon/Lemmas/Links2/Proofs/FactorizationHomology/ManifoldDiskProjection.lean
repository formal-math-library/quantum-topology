/-
The projection from the disks over a manifold to the disks.
-/
import Canon.HomologyTheories.Proofs.Sifted.ManifoldCover
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiskProjection
import Canon.Published2.InfinityCat.FullSliceForget

/-!
# The projection from the disks over a manifold

The proofs take the simplices of the slice over a finitary manifold `M` all of whose vertices are
disks, with their projection to the disks, `HomologyTheories.MfldCat.diskProj M`.  Over the disks
they are equivalent to the official ∞-category of disks over `M` with its projection
`Published2.fullSlice.forget`, in every dimension.

## Main result

* `Published2.Links.FactorizationHomology.exists_isEquivalenceOver_mfldDiskProj`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat HomologyTheories MfldCat

namespace Published2.Links.FactorizationHomology

/-- **The disks over a manifold**: for every finitary manifold `M` of any dimension, the projection
`HomologyTheories.MfldCat.diskProj M` of the proofs is equivalent, over the ∞-category of disks, to
the official projection `Published2.fullSlice.forget` from the disks over `M`. -/
theorem exists_isEquivalenceOver_mfldDiskProj {n : ℕ} (M : MfldCat.{u} n) :
    ∃ e : (overVertex.fullSlice M.nerveVertex IsNerveDiskVertex : SSet.{u + 1}) ⟶
        (Published2.fullSlice ((SimplicialNerve (Objs.{u} n)).fullSubcomplex_o IsNerveDiskVertex)
          (yonedaEquiv.symm M.nerveVertex) : SSet.{u + 1}),
      IsEquivalenceOver (diskProj M) (Published2.fullSlice.forget _ _) e :=
  exists_isEquivalenceOver_toPart

end Published2.Links.FactorizationHomology
