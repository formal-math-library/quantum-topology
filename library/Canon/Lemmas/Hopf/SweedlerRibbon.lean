/-
Sweedler's Hopf algebra as a ribbon Hopf algebra with a left integral.
-/
import Canon.Hopf.Integral
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.RibbonCurl
import Canon.Lemmas.Hopf.SweedlerIntegral

/-!
# Sweedler's Hopf algebra is a ribbon Hopf algebra

Over a commutative ring `k` in which `2` is invertible, Sweedler's Hopf algebra with the
triangular R-matrix `R_a` is a ribbon Hopf algebra with ribbon element `1` and balancing element
`g`, and the coordinate along `x` is a left integral on it.  It is not unimodular, so it has
all data of the Hennings algorithm but one.

## Main results

* `Hopf.Sweedler.exists_isRibbonElement_sum`: the ribbon structure in terms of the eight legs
  of `R_a`.
* `Hopf.Sweedler.isLeftIntegralOn_coeffXLin`.
-/

open TensorProduct HopfAlgebra

namespace Hopf

namespace Sweedler

variable {k : Type*} [CommRing k]

/-- The ribbon structure of Sweedler's Hopf algebra in terms of the eight legs of `R_a`: the sum
of the legs has the ribbon element `1`, whose balancing element is `g`. -/
theorem exists_isRibbonElement_sum {h : k} (hh : 2 * h = 1) (a : k) :
    ∃ v : Sweedler k,
      IsRibbonElement k (∑ j, (h • rLegFst a j) ⊗ₜ[k] rLegSnd j) v ∧
        ((gUnit : (Sweedler k)ˣ) : Sweedler k) =
          balancingElement k (∑ j, (h • rLegFst a j) ⊗ₜ[k] rLegSnd j) v := by
  rw [← rMatrix_eq_sum]
  refine ⟨1, isRibbonElement_one_iff.mpr (isTriangular_rMatrix hh a), ?_⟩
  rw [balancingElement_one, drinfeldElement_rMatrix hh a]
  rfl

/-- The coordinate along `x` is a left integral on Sweedler's Hopf algebra. -/
theorem isLeftIntegralOn_coeffXLin :
    IsLeftIntegralOn k (coeffXLin : Sweedler k →ₗ[k] k) :=
  rid_lTensor_coeffXLin_comul

end Sweedler

end Hopf
