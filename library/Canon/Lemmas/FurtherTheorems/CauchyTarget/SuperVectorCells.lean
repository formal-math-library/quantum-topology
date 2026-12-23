/-
Super vector spaces as an object of `2Vect_ℂ`.
-/
import Canon.Lemmas.DelignePseudomonoid.SuperVectorModel
import Canon.Lemmas.FurtherTheorems.CauchyTarget.BraidedCells

/-!
# Super vector spaces in `2Vect_ℂ`

* `FurtherTheorems.CauchyTarget.ofFinSemisimple`: a finite semisimple linear category as a Cauchy
  complete one.
* `FurtherTheorems.CauchyTarget.sVec`: super vector spaces, with their braided monoidal structure.
* `FurtherTheorems.CauchyTarget.oddLine`: the odd line, whose self-braiding is `-1`.
* `FurtherTheorems.CauchyTarget.nonempty_superCells`: super vector spaces have cells.
-/

universe u

open CategoryTheory Bicategory MonoidalCategory HandleCalculus.CompletedTensor PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

noncomputable section

namespace FurtherTheorems.CauchyTarget

/-- A finite semisimple linear category, as a Cauchy complete one. -/
abbrev ofFinSemisimple {k : Type u} [Field k] (C : FinSemisimpleLinCat.{u, u, u + 1} k) :
    TwoVect.{u, u, u + 1} k :=
  ⟨{ carrier := C.carrier
     isCauchyComplete :=
      { toHasFiniteBiproducts := C.finiteSemisimple.toHasFiniteBiproducts
        toIsIdempotentComplete := C.finiteSemisimple.toIsIdempotentComplete } }⟩

/-- Super vector spaces as a Cauchy complete linear category. -/
abbrev sVec : TwoVect.{0, 0, 1} ℂ :=
  ofFinSemisimple FinSemisimpleLinCat.sVecObj

/-- The tensor product of super vector spaces. -/
abbrev monoidalSVec : MonoidalCategory (Ob sVec) :=
  inferInstanceAs (MonoidalCategory SVecFD)

attribute [local instance] monoidalSVec

/-- The braiding of super vector spaces. -/
abbrev braidedSVec : BraidedCategory (Ob sVec) :=
  inferInstanceAs (BraidedCategory SVecFD)

attribute [local instance] braidedSVec

/-- The odd line, an object of `sVec`. -/
def oddLine : Ob sVec :=
  SVecFD.odd

/-- The self-braiding of the odd line is `-1`. -/
theorem braiding_oddLine : (β_ oddLine oddLine).hom = -𝟙 (oddLine ⊗ oddLine) :=
  SVecFD.braiding_odd

/-- Cells in `2Vect_ℂ` which give to super vector spaces their braided monoidal structure. -/
abbrev SuperCells (V : CompletedSymMonBicat ℂ) :=
  BraidedCells V sVec

/-- The cells of super vector spaces exist. -/
theorem nonempty_superCells (V : CompletedSymMonBicat ℂ) : Nonempty (SuperCells V) :=
  have : MonoidalPreadditive (Ob sVec) := inferInstanceAs (MonoidalPreadditive SVecFD)
  have : MonoidalLinear ℂ (Ob sVec) := inferInstanceAs (MonoidalLinear ℂ SVecFD)
  nonempty_braidedCells V sVec

end FurtherTheorems.CauchyTarget

end
