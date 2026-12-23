/-
The disks among the oriented surfaces, in the notation of the extension of disk algebras.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.DiskRestriction
import Canon.Published2.FactorizationHomology.DiskSurfaces

/-!
# The disks among the oriented surfaces

The proof that a disk algebra extends to surfaces restricts the extension to the disks, which it
takes to be the part of the ∞-category of oriented surfaces that lies in the operad of disks.

## Main results

* `Published2.Links.DisksInSurfaces.disksInSurfaces_eq_diskSurfaces`: it is the official full
  subcategory of discs. -/

universe w

namespace Published2.Links.DisksInSurfaces

/-- **The disks among the surfaces.**  The disks of the proof are the official full subcategory of
discs without boundary of the ∞-category of oriented surfaces. -/
theorem disksInSurfaces_eq_diskSurfaces :
    _root_.FactorizationHomology.Bridge.disksInSurfaces.{w} =
      FactorizationHomology.diskSurfaces false false :=
  rfl

end Published2.Links.DisksInSurfaces
