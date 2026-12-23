import Canon.Lemmas.Links.Proofs.DrinfeldDouble.ToRightCentre

/-!
# From representations of the Drinfeld double to the centre

Let `H` be a finite-dimensional Hopf algebra with Drinfeld double `D(H)`. A representation of `D(H)`
is an object of the centre of the category of representations of `H`. The functor
`Hopf.DoubleCenter.toCenter` uses half-braidings `V ⊗ X ≅ X ⊗ V`, and
`Published.DrinfeldDouble.toCenter` uses half-braidings `X ⊗ V ≅ V ⊗ X`. Inverting half-braidings is
a strict isomorphism `CategoryTheory.Center.leftToRight` between the two centres, and it carries one
functor to the other.

## Main results

* `Published.Links.DoubleToCenter.toCenter_comp_leftToRight`: the functors agree.
* `Published.Links.DoubleToCenter.leftToRight_obj_toCenterObj`,
  `Published.Links.DoubleToCenter.leftToRight_map_toCenterMap`: their values at objects and
  morphisms agree.
-/

universe u

namespace Published.Links.DoubleToCenter

open CategoryTheory
open Hopf (FDRep)
open Hopf.DoubleCenter (toCenterObj toCenterMap)

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in
/-- **The functors to the centre agree.** The functor `Hopf.DoubleCenter.toCenter` followed by the
inversion of half-braidings is `Published.DrinfeldDouble.toCenter`. -/
theorem toCenter_comp_leftToRight :
    Hopf.DoubleCenter.toCenter ⋙ Center.leftToRight (FDRep k H) =
      Published.DrinfeldDouble.toCenter :=
  ToRightCentre.toRightCenter_eq_toCenter

variable (k H) in
/-- The functor `Hopf.DoubleCenter.toCenter` is `Published.DrinfeldDouble.toCenter` with inverted
half-braidings. -/
theorem toCenter_comp_rightToLeft :
    Published.DrinfeldDouble.toCenter ⋙ Center.rightToLeft (FDRep k H) =
      Hopf.DoubleCenter.toCenter := by
  rw [← toCenter_comp_leftToRight, Functor.assoc, Center.leftToRight_rightToLeft, Functor.comp_id]

/-- **The objects of the centre agree.** With inverted half-braiding, the object
`Hopf.DoubleCenter.toCenterObj` of the centre is the value of `Published.DrinfeldDouble.toCenter` at
the representation. -/
theorem leftToRight_obj_toCenterObj (M : FDRep k (Hopf.DrinfeldDouble k H)) :
    (Center.leftToRight (FDRep k H)).obj (toCenterObj M) =
      Published.DrinfeldDouble.toCenter.obj M :=
  Functor.congr_obj (toCenter_comp_leftToRight k H) M

/-- **The morphisms of the centre agree.** With inverted half-braidings, the morphism
`Hopf.DoubleCenter.toCenterMap` of the centre is the value of `Published.DrinfeldDouble.toCenter` at
the morphism of representations. -/
theorem leftToRight_map_toCenterMap {M N : FDRep k (Hopf.DrinfeldDouble k H)} (f : M ⟶ N) :
    HEq ((Center.leftToRight (FDRep k H)).map (toCenterMap f))
      (Published.DrinfeldDouble.toCenter.map f) :=
  Functor.hcongr_hom (toCenter_comp_leftToRight k H) f

end Published.Links.DoubleToCenter
