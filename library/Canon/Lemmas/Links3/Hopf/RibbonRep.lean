import Canon.Hopf.FDRep.RibbonCategory
import Canon.TensorCat.LinearRibbonCat

/-!
# The representations of a ribbon Hopf algebra as one ribbon category

The finite-dimensional representations of a ribbon Hopf algebra over a field with the braiding of
the R-matrix and the twist of the ribbon element, as an object of `TensorCat.LinearRibbonCat`.
-/

open scoped TensorProduct

namespace Hopf.FDRep

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The ribbon category of the finite-dimensional representations of a ribbon Hopf algebra. -/
noncomputable abbrev linearRibbonCat (hv : IsRibbonElement k R v) :
    TensorCat.LinearRibbonCat k where
  Obj := FDRep k A
  braided := (ribbonCategory hv).1.1
  twist := (ribbonCategory hv).1.2
  isRibbon := (ribbonCategory hv).2

end Hopf.FDRep
