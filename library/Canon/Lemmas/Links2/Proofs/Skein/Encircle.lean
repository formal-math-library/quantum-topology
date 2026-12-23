/-
A strand encircled by a loop: the endomorphism of the proofs is the official one.
-/
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.Links2.Proofs.PartialTrace.Pivotal
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Colours
import Canon.Published2.RibbonCategory.Encircle

/-!
# A strand encircled by a loop

`Canon.Skein.loopEndomorphism X f` and the official `Published2.RibbonCategory.encircle θ f X` close
a loop with the coupon `f` around a strand coloured `X`.  The coupon stands on two sides of a
crossing, past which it slides.

## Main results

* `Published2.Links.Encircle.loopEndomorphism_eq_encircle`: the two endomorphisms agree.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.Encircle

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V]

/-- **The endomorphism `Canon.Skein.loopEndomorphism` of a strand encircled by a loop is the
official `Published2.RibbonCategory.encircle`** for the twist of the ribbon category, for all
objects and all coupons. -/
theorem loopEndomorphism_eq_encircle (X : V) {W : V} (f : W ⟶ W) :
    Canon.Skein.loopEndomorphism X f = RibbonCategory.encircle (TensorCat.otherTwist V) f X := by
  rw [Canon.Skein.loopEndomorphism, RibbonCategory.encircle,
    PartialTrace.rightPartialTrace_eq_modifiedTrace,
    BraidedCategory.braiding_naturality_right_assoc]
  congr 1
  ext Y
  exact (Iso.comp_inv_eq (asIso (TensorCat.drinfeldMorphism Y))).2 rfl

end Published2.Links.Encircle
