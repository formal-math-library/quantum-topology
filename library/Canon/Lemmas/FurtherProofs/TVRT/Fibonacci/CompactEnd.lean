/-
The endofunctors of a central algebra that are 3-morphisms of `BrFus`.
-/
import Canon.PrTensor.SubBrTens

/-!
# Compact endofunctors of a central algebra

The endomorphisms of the identity of a central algebra in `BrFus` are the centred endofunctors of
its regular bimodule category that preserve compact objects.

* `FurtherProofs.TVRT.CompactEnd`: the category of these endofunctors.
-/

open CategoryTheory PrTensor

universe u

namespace FurtherProofs.TVRT

/-- The centred endofunctors of the regular bimodule category of a central algebra that preserve
compact objects. -/
abbrev CompactEnd {k : Type u} [Field k] {X Y : BrTensCat k} (C : CentralAlg X Y) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun F : CenteredBimod.regular C ⟶ CenteredBimod.regular C =>
    SubBrTens.IsBrFus.IsThree F

end FurtherProofs.TVRT
