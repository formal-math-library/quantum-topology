/-
The diagram of a disk algebra at the disks over a surface.
-/
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DisksOver
import Canon.Published2.InfinityCat.FullSliceForget

/-!
# The diagram of a disk algebra at the disks over a surface

Factorization homology of a surface `M` with coefficients in `A` is the colimit of the diagram
`Disk_{/M} ⟶ Disk ⟶ Pr` that sends an embedding of a union of disks in `M` to the value of `A` at
this union.  The proofs keep the diagram as data at the vertices, edges and triangles of its shape
(`FactorizationHomology.Bridge.diskEnd`).

## Main result

* `Published2.Links.DisksOver.toHom_diskEnd`: these data are the official projection from the disks
  over `M` to the disks, followed by `A`.
-/

universe w

open CategoryTheory SSet InfinityCat FactorizationHomology

namespace Published2.Links.DisksOver

variable {k : Type w} [CommRing k]

/-- **The diagram of a disk algebra at the disks over a surface.**  For a map `A` from the disks to
the locally presentable `k`-linear categories and an oriented surface `M`, the data
`Bridge.diskEnd A M` of the proofs are those of the diagram `Disk_{/M} ⟶ Disk ⟶ Pr`, the official
projection `Published2.fullSlice.forget` followed by `A`. -/
theorem toHom_diskEnd (A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k)
    (M : Surface.{w + 1} false) :
    (Bridge.diskEnd A M).toHom =
      fullSlice.forget (Mfld2Op.disksPart.{w + 1} false) (yonedaEquiv.symm (Mfld2Op.vertex M)) ≫
        (Disk2Op.{w + 1} false false).fromPreimage _ ≫ A :=
  Bridge.CellMap.toHom_ofHom _

end Published2.Links.DisksOver
