/-
The Drinfel'd element of the semion quasi-Hopf algebra for every antipode of its gauge class.
-/
import Canon.Hopf.QuasiRibbon
import Canon.Lemmas.Hopf.QuasiDrinfeld
import Mathlib.Tactic.LinearCombination

/-!
# The Drinfel'd element of the semion quasi-Hopf algebra

The semion quasi-Hopf algebra is the algebra of functions on the group `ℤˣ` of order two with
the associator of value `-1` at `(-1, -1, -1)`. Its antipodes are `(id, α, β)` with
`α(-1) = -x` and `β(-1) = x⁻¹` for a unit `x`. For a two-tensor with value `i` at `(-1, -1)`
the Drinfel'd element has the values `1` and `i`, whatever `x` is
(`Hopf.FunAlg.quasiDrinfeldElement_sign_gauge`).
-/

open TensorProduct

namespace Hopf

namespace FunAlg

universe u

variable {k : Type u} [CommRing k]

/-- The Drinfel'd element of the functions on the group of order two with the associator of
value `-1` at `(-1, -1, -1)`, the antipode `(id, α, β)` with `α(-1) = -x` and `β(-1) = x⁻¹`
for a unit `x`, and the tensor with value `i` at `(-1, -1)`: the function with the values
`1` at `1` and `i` at `-1`. -/
theorem quasiDrinfeldElement_sign_gauge (i : k) (x : kˣ) :
    quasiDrinfeldElement LinearMap.id (fun g : ℤˣ => if g = -1 then -(x : k) else 1)
        (fun g : ℤˣ => if g = -1 then ((x⁻¹ : kˣ) : k) else 1)
        (unitThree (signCocycle k))⁻¹.val
        (tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then i else 1) =
      fun g : ℤˣ => if g = -1 then i else 1 := by
  funext g
  rw [id_eq_pull]
  change quasiDrinfeldElement (pull k id).toLinearMap _ _
    (tensorThree fun a b c : ℤˣ => (((signCocycle k a b c)⁻¹ : kˣ) : k)) _ g = _
  rw [quasiDrinfeldElement, drinfeld_apply]
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp [signCocycle]
  · have hx : ((x⁻¹ : kˣ) : k) * x = 1 := x.inv_mul
    simp only [id, signCocycle, and_self, if_true, Units.val_neg, Units.val_one, inv_neg,
      inv_one]
    linear_combination i * hx

end FunAlg

end Hopf
