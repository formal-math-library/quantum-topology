/-
The disks among the finitary manifolds and the official operad of disks.
-/
import Canon.HomologyTheories.Proofs.Small.MemberSlices

/-!
# The ∞-category of disks

The proofs on homology theories take the disks as a part of the ∞-category of finitary manifolds,
while officially `FactorizationHomology.DiskOp` is a part of their symmetric monoidal ∞-category.

## Main results

* `Published2.Links.DisksPart.exists_iso_underlying`: the disks of the proofs are the underlying
  ∞-category of the official symmetric monoidal ∞-category of disks. -/

universe u

open CategoryTheory InfinityCat FactorizationHomology

namespace Published2.Links.DisksPart

/-- **The ∞-category of disks.**  The ∞-category of disks of the proofs is isomorphic to the
underlying ∞-category of the official symmetric monoidal ∞-category of disks, in a way compatible
with the inclusions in the finite families of manifolds. -/
theorem exists_iso_underlying (n : ℕ) :
    ∃ e : (HomologyTheories.disksPart.{u} n : SSet.{u + 1}) ≅
        (underlying ((DiskOp.{u} n).ι ≫ MfldOp.proj.{u} n) : SSet.{u + 1}),
      e.hom ≫ (underlying ((DiskOp.{u} n).ι ≫ MfldOp.proj n)).ι ≫ (DiskOp n).ι =
        (HomologyTheories.disksPart n).ι ≫ (underlying (MfldOp.proj n)).ι :=
  ⟨{ hom := { app := fun _ => ↾fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩ }
     inv := { app := fun _ => ↾fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩ } }, rfl⟩

end Published2.Links.DisksPart
