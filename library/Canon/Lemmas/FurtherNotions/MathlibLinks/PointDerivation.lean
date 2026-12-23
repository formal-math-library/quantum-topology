import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.RingTheory.Derivation.Basic

/-!
# Point derivations of a Hopf algebra as derivations

The counit makes the base ring `k` a module over a Hopf algebra `H`.  A point derivation of `H` is
a `k`-linear derivation of `H` with values in this module.

## Main results

* `FurtherNotions.MathlibLinks.derivationEquiv`: the linear equivalence between
  `HopfAlgebra.PointDerivation k H` and the derivations `Derivation k H k`.
-/

noncomputable section

namespace FurtherNotions.MathlibLinks

open Coalgebra HopfAlgebra

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The base ring as a module over the Hopf algebra, which acts through the counit. -/
abbrev counitModule : Module H k :=
  Module.compHom k (Bialgebra.counitAlgHom k H).toRingHom

attribute [local instance] counitModule in
/-- The point derivations are the derivations with values in the base ring, on which the Hopf
algebra acts through the counit. -/
def derivationEquiv : PointDerivation k H ≃ₗ[k] Derivation k H k where
  toFun ξ := Derivation.mk' (PointDerivation.toForm k H ξ) fun a b => by
    rw [PointDerivation.toForm_mul, mul_comm (PointDerivation.toForm k H ξ a)]
    rfl
  map_add' ξ η := Derivation.ext fun a => by
    simp
  map_smul' c ξ := Derivation.ext fun a => by
    simp
  invFun D := PointDerivation.mk D fun a b =>
    (D.leibniz a b).trans (congrArg (counit a * D b + ·) (mul_comm (counit b) (D a)))
  left_inv ξ := PointDerivation.ext fun a => rfl
  right_inv D := Derivation.ext fun a => rfl

attribute [local instance] counitModule in
/-- The equivalence keeps the values. -/
theorem derivationEquiv_apply (ξ : PointDerivation k H) (a : H) :
    derivationEquiv k H ξ a = PointDerivation.toForm k H ξ a :=
  rfl

end FurtherNotions.MathlibLinks
