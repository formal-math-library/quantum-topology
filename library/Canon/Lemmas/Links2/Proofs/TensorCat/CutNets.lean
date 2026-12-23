/-
Cut nets on the annulus: the spaces used in the proofs are the official ones.
-/
import Canon.Lemmas.TensorCat.CutNetsSemisimple
import Canon.TensorCat.TubeCategory

/-!
# Cut nets on the annulus

A proof about string nets writes out the space of nets on the annulus as a quotient of the direct
sum of the spaces of cut nets `X ⊗ V ⟶ W ⊗ X` by the slides across the cut.  The slides are the
official ones of the tube category, so that the space of nets is the official one too.

## Main results

* `Published2.Links.CutNets.slide_eq`: the slides agree.
* `Published2.Links.CutNets.hom_eq`: the spaces of nets agree.
* `Published2.Links.CutNets.mk_eq`: the classes of the cut nets agree.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.CutNets

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The slides across the cut are the official ones, for all boundary values in every linear
monoidal category. -/
theorem slide_eq (V W : C) : TensorCat.CutNets.slide k V W = TensorCat.Tube.slide k V W := rfl

/-- The space of nets on the annulus is the official one, for all boundary values in every linear
monoidal category. -/
theorem hom_eq (V W : C) : TensorCat.CutNets.Hom k V W = TensorCat.Tube.Hom k V W := rfl

/-- A cut net has the same class in both forms of the space of nets. -/
theorem mk_eq (V W X : C) : (TensorCat.CutNets.mk k X : (X ⊗ V ⟶ W ⊗ X) →ₗ[k] _) =
    TensorCat.Tube.mk k X := rfl

end Published2.Links.CutNets
