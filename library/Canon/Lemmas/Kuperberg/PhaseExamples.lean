/-
Normalised pairs of right integrals of Sweedler's algebra, of the Taft algebra of dimension nine
and of Nichols' algebra `E(2)`.
-/
import Canon.Lemmas.Kuperberg.Phase
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.SweedlerIntegral
import Canon.Lemmas.Hopf.Taft
import Canon.Lemmas.Hopf.NicholsTwo

/-!
# Normalised pairs of right integrals of three small Hopf algebras

* `Kuperberg.sweedlerPair k`: on Sweedler's four-dimensional algebra, minus the coordinate along
  `g * x` and the element `x - g * x`.
* `Kuperberg.taftPair ζ`: on the Taft algebra of dimension nine, the coordinate along `x²` and
  the element `x² * (1 + g + g²)`.
* `Kuperberg.nicholsTwoPair k`: on Nichols' algebra `E(2)`, the coordinate along `x * y` and the
  element `x * y + c * x * y`.

A pair is determined by its integral and by its co-integral
(`Kuperberg.IntegralPair.eq_of_integral_eq`, `Kuperberg.IntegralPair.eq_of_cointegral_eq`).
-/

open Hopf Coalgebra HopfAlgebra

namespace Kuperberg

section Sweedler

variable (k : Type*) [Field k]

/-- The normalised pair of right integrals of Sweedler's algebra: minus the coordinate along
`g * x` on the algebra and the element `x - g * x` in it. -/
noncomputable def sweedlerPair : IntegralPair k (Sweedler k) :=
  IntegralPair.mk (-Sweedler.coeffGXLin) (Sweedler.x - Sweedler.gx)
    (fun a => by
      have h := Sweedler.lid_rTensor_coeffGXLin_comul (R := k) a
      simp only [LinearMap.rTensor_neg, LinearMap.neg_apply, map_neg, h, neg_smul])
    (fun a => Sweedler.x_sub_gx_mul a) (by simp)

/-- The integral of the pair of Sweedler's algebra is minus the coordinate along `g * x`. -/
@[simp] theorem sweedlerPair_integral : (sweedlerPair k).integral = -Sweedler.coeffGXLin := rfl

/-- The co-integral of the pair of Sweedler's algebra is `x - g * x`. -/
@[simp] theorem sweedlerPair_cointegral :
    (sweedlerPair k).cointegral = Sweedler.x - Sweedler.gx := rfl

end Sweedler

section Taft

variable {k : Type*} [Field k] (ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0})

/-- The normalised pair of right integrals of the Taft algebra of dimension nine: the coordinate
along `x²` on the algebra and the element `x² * (1 + g + g²)` in it. -/
noncomputable def taftPair : IntegralPair k (Taft ζ) :=
  IntegralPair.mk (Taft.topCoeff ζ) (Taft.cointegral ζ)
    (fun a => Taft.lid_rTensor_topCoeff_comul ζ a) (fun a => Taft.cointegral_mul ζ a)
    (Taft.topCoeff_cointegral ζ)

/-- The integral of the pair of the Taft algebra is the coordinate along `x²`. -/
@[simp] theorem taftPair_integral : (taftPair ζ).integral = Taft.topCoeff ζ := rfl

/-- The co-integral of the pair of the Taft algebra is `x² * (1 + g + g²)`. -/
@[simp] theorem taftPair_cointegral : (taftPair ζ).cointegral = Taft.cointegral ζ := rfl

end Taft

section NicholsTwo

variable (k : Type*) [Field k]

/-- The normalised pair of right integrals of Nichols' algebra `E(2)`: the coordinate along
`x * y` on the algebra and the element `x * y + c * x * y` in it. -/
noncomputable def nicholsTwoPair : IntegralPair k (NicholsTwo k) :=
  IntegralPair.mk NicholsTwo.coeffXYLin (NicholsTwo.xy + NicholsTwo.cxy)
    (fun a => NicholsTwo.lid_rTensor_coeffXYLin_comul a) (fun a => NicholsTwo.integral_mul a)
    (by simp)

/-- The integral of the pair of Nichols' algebra is the coordinate along `x * y`. -/
@[simp] theorem nicholsTwoPair_integral :
    (nicholsTwoPair k).integral = NicholsTwo.coeffXYLin := rfl

/-- The co-integral of the pair of Nichols' algebra is `x * y + c * x * y`. -/
@[simp] theorem nicholsTwoPair_cointegral :
    (nicholsTwoPair k).cointegral = NicholsTwo.xy + NicholsTwo.cxy := rfl

end NicholsTwo

end Kuperberg
