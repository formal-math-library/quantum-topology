/-
Laurent polynomials over Sweedler's Hopf algebra as a unimodular ribbon Hopf algebra.
-/
import Canon.Lemmas.Hopf.LaurentIntegral
import Canon.Lemmas.Hopf.LaurentRibbon
import Canon.Lemmas.Hopf.SweedlerRibbon

/-!
# Laurent polynomials over Sweedler's Hopf algebra

The Laurent polynomials over Sweedler's Hopf algebra are an infinite-dimensional Hopf algebra
without nonzero integrals in it, hence unimodular (`Hopf.isUnimodular_laurentPolynomial`); with
the R-matrix `R_a`, the ribbon element `1` and the balancing element `g` of Sweedler's Hopf
algebra they are a ribbon Hopf algebra; and the coordinate along `x` of the constant coefficient
is a left integral on them that is not a right integral
(`Hopf.Sweedler.not_isRightIntegralOn_coeffXLin_comp_laurentCoeffZero`).  So left and right
integrals on a unimodular ribbon Hopf algebra are told apart.

## Main results

* `Hopf.Sweedler.gLaurentUnit`: the generator `g` as a unit of the Laurent polynomials.
* `Hopf.Sweedler.exists_isRibbonElement_sum_laurent`: the ribbon structure in terms of the
  eight legs of `R_a`.
-/

open TensorProduct HopfAlgebra LaurentPolynomial

namespace Hopf

namespace Sweedler

variable {k : Type*} [CommRing k]

/-- The generator `g` of Sweedler's Hopf algebra as a unit of the Laurent polynomials over
it. -/
noncomputable def gLaurentUnit : ((Sweedler k)[T;T⁻¹])ˣ :=
  Units.map (laurentC k (Sweedler k) : Sweedler k →* (Sweedler k)[T;T⁻¹]) gUnit

/-- The unit `Hopf.Sweedler.gLaurentUnit` is the constant `g`. -/
@[simp] theorem coe_gLaurentUnit :
    ((gLaurentUnit : ((Sweedler k)[T;T⁻¹])ˣ) : (Sweedler k)[T;T⁻¹]) = C g := rfl

/-- The ribbon structure of the Laurent polynomials over Sweedler's Hopf algebra in terms of
the eight legs of `R_a`: the sum of the legs has a ribbon element, the constant `1`, whose
balancing element is the constant `g`. -/
theorem exists_isRibbonElement_sum_laurent {h : k} (hh : 2 * h = 1) (a : k) :
    ∃ v : (Sweedler k)[T;T⁻¹],
      IsRibbonElement k (∑ j, C (h • rLegFst a j) ⊗ₜ[k] C (rLegSnd j)) v ∧
        ((gLaurentUnit : ((Sweedler k)[T;T⁻¹])ˣ) : (Sweedler k)[T;T⁻¹]) =
          balancingElement k (∑ j, C (h • rLegFst a j) ⊗ₜ[k] C (rLegSnd j)) v := by
  obtain ⟨v, hv, hg⟩ := exists_isRibbonElement_sum hh a
  have hsum : Algebra.TensorProduct.map (laurentC k (Sweedler k)) (laurentC k (Sweedler k))
      (∑ j, (h • rLegFst a j) ⊗ₜ[k] rLegSnd j) =
      ∑ j, C (h • rLegFst a j) ⊗ₜ[k] C (rLegSnd j) := by
    rw [map_sum]
    rfl
  refine ⟨laurentC k (Sweedler k) v, hsum ▸ hv.laurent, ?_⟩
  rw [← hsum, balancingElement_laurent _ hv.isUnit_ribbon, ← hg]
  rfl

end Sweedler

end Hopf
