/-
The integrals of the handle Hopf algebra absorb on both sides.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.TwoSidedIntegrals
import Canon.Lemmas.Kirby.Handlebody.HandleRibbon

/-!
# Both sides of the integrals of the genus one handlebody

The integral form and the integral element of the object `1` are fixed by its invertible antipode,
so each absorbs on both sides, as equalities of handlebodies up to 2-deformation.

## Main results

* `Kirby.HandlebodyCat.comulHandle_integral_left`, `cointegralHandle_mul`.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.HandlebodyCat

/-- The integral form absorbs on the left. -/
theorem comulHandle_integral_left :
    comulHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom = integralHandle ≫ unitHandle :=
  let := handleHopf
  HopfPairing.integralForm_left integralHandle antipodeInvHandle antipodeHandle_comp_inv.1
    antipodeHandle_integral comulHandle_integral

/-- The integral element absorbs on the left. -/
theorem cointegralHandle_mul :
    (λ_ one).inv ≫ cointegralHandle ▷ one ≫ mulHandle = counitHandle ≫ cointegralHandle :=
  let := handleHopf
  HopfPairing.integral_left cointegralHandle antipodeInvHandle antipodeHandle_comp_inv.2
    cointegralHandle_antipode mul_cointegralHandle

end Kirby.HandlebodyCat
