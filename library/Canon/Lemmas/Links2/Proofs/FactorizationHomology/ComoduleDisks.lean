import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.Algebra

/-!
# The disk algebra of comodules

For a commutative Hopf algebra `H` over a field the proofs construct a map `comodDisk` from the
oriented disks to the operad of locally presentable linear categories.  Officially it is a disk
algebra of the braided category of comodules over `H` with the trivial twist.

## Main results

* `Published2.Links.FactorizationHomology.isDiskAlgebraOf_comodDisk`
-/

universe w

open CategoryTheory FactorizationHomology.Bridge

namespace Published2.Links.FactorizationHomology

/-- **The map `comodDisk` is the disk algebra of comodules.**  It is the official notion for one
braided category with a twist: the comodules over a commutative Hopf algebra over a field, with the
identity as twist. -/
theorem isDiskAlgebraOf_comodDisk (k : Type w) [Field k] (H : Type w) [CommRing H]
    [HopfAlgebra k H] [IsLocallyPresentable.{w} (Comod.{w, w, w} k H)] :
    _root_.FactorizationHomology.IsDiskAlgebraOf (comodDisk k H) ⟨Comod.{w, w, w} k H⟩
      (Iso.refl _) :=
  ⟨isDiskAlgebra_comodDisk k H, isBalancedBraidedImage_comodDisk k H⟩

end Published2.Links.FactorizationHomology
