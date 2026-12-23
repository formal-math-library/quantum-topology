/-
The braiding of the representations of the Drinfeld double is that of the centre.
-/
import Canon.Lemmas.SharedLemmas.Switch.DoubleCentre.Centre

/-!
# The braiding of the representations of the Drinfeld double

A representation of the Drinfeld double `D(H)` is a representation of `H` with half-braidings.  The
braiding of two representations of `D(H)` is the half-braiding of the second one on the first one,
as in the centre of the representations of `H`.

## Main result

* `Hopf.DrinfeldDouble.eq_fdRepBraidedCategory_iff`
-/

universe u

namespace Hopf.DrinfeldDouble

open CategoryTheory SharedLemmas.DoubleCentre

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **The braiding of the double is the braiding of the centre**: it is the only one that is on each
representation the half-braiding of the other. -/
theorem eq_fdRepBraidedCategory_iff (B : BraidedCategory (FDRep k (DrinfeldDouble k H))) :
    B = fdRepBraidedCategory k H ↔ ∀ U V : FDRep k (DrinfeldDouble k H),
      FDRep.underlyingMap (B.braiding U V).hom =
        FDRep.underlyingMap ((centreBraiding V).β ((restrictMop k H).obj U)).hom.unmop := by
  have h (U V : FDRep k (DrinfeldDouble k H)) :
      FDRep.underlyingMap ((fdRepBraidedCategory k H).braiding U V).hom =
        FDRep.underlyingMap ((centreBraiding V).β ((restrictMop k H).obj U)).hom.unmop :=
    braidMap_rMatrix U V
  refine ⟨fun e => e ▸ h, fun hB => ?_⟩
  have hb : B.braiding = (fdRepBraidedCategory k H).braiding :=
    funext₂ fun U V => Iso.ext (FDRep.hom_ext ((hB U V).trans (h U V).symm))
  revert hb
  generalize fdRepBraidedCategory k H = B'
  cases B
  cases B'
  rintro rfl
  rfl

end Hopf.DrinfeldDouble
