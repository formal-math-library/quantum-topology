/-
The Hopf object of a finite-dimensional Hopf algebra has a system of integrals.
-/
import Canon.Kuperberg.HopfObject
import Canon.Lemmas.Hopf.FGObject
import Canon.Lemmas.Kuperberg.Phase

/-!
# Integrals of finite-dimensional Hopf algebras

A finite-dimensional Hopf algebra over a field is a Hopf object of the category of
finite-dimensional vector spaces. It has a system of integrals and cointegrals: a normalised pair of
right integrals and the left integrals that come from it.

## Main results

* `Kuperberg.nonempty_integrals`.
-/

open Hopf

universe u

namespace Kuperberg

/-- The Hopf object of a finite-dimensional Hopf algebra has a system of integrals. -/
theorem nonempty_integrals (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] : Nonempty (Integrals (Hopf.fgObject k H).X) := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  exact ⟨{
    rightIntegral := fgForm P.integral
    leftIntegral := fgForm (twistedIntegral P 1)
    rightCointegral := fgVector P.cointegral
    leftCointegral := fgVector (twistedCointegral P 1)
    comul_rightIntegral := (comul_fgForm_whiskerRight_iff _).2 P.isRightIntegralOn
    comul_leftIntegral :=
      (comul_whiskerLeft_fgForm_iff _).2 (isLeftIntegralOn_twistedIntegral_one P)
    rightCointegral_mul := (fgVector_whiskerRight_mul_iff _).2 P.isRightIntegral
    leftCointegral_mul :=
      (whiskerLeft_fgVector_mul_iff _).2 (isLeftIntegral_twistedCointegral_one P)
    rightCointegral_rightIntegral := (fgVector_comp_fgForm_eq_id_iff _ _).2 P.integral_cointegral
    leftCointegral_rightIntegral :=
      (fgVector_comp_fgForm_eq_id_iff _ _).2 (integral_twistedCointegral_one P)
    rightCointegral_leftIntegral :=
      (fgVector_comp_fgForm_eq_id_iff _ _).2 (twistedIntegral_one_cointegral P) }⟩

end Kuperberg
