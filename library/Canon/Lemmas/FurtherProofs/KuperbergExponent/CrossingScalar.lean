/-
The scalar of one crossing between the right cointegral and the right integral of a Hopf object.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Radford
import Canon.Lemmas.Kuperberg.ObjectCode
import Canon.Lemmas.Kuperberg.ObjectIntegrals
import Canon.Lemmas.Kuperberg.TypedBridge

/-!
# The scalar of one crossing

Let `H` be a Hopf object with a system of integrals, with phase elements `a` and `α` and the scalar
`q = α(a)`. A crossing with the powers `s` of the antipode and `t` of the tilt, between the right
cointegral and the right integral, gives a power of `q` that depends on `s` alone.

## Main results

* `FurtherProofs.KuperbergExponent.right_crossing_right`: it is `q` to the power `s / 2`, rounded
  up.
-/

open CategoryTheory MonoidalCategory Kuperberg AdditionalLemmas.Hennings
open scoped MonObj ComonObj HopfObj

universe v u

namespace FurtherProofs.KuperbergExponent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] (P : Integrals H)

/-- The endomorphism of a crossing for integrals to the unit object is that for integrals of any
type. -/
theorem crossing_eq_typed (s t : ℤ) :
    P.crossing s t = AdditionalLemmas.Hennings.crossing P.typed s t := by
  have h := (P.typed_isDualPhase_iff _).1 (isDualPhase_dualPhase P.typed)
  rw [AdditionalLemmas.Hennings.crossing, Supplements.TypedSystem.zpow_tilt_comp_zpow_antipode
    (antipodeAut_hom P.typed) (tiltAut_hom P.typed), h]
  rfl

/-- **The scalar of one crossing** between the right cointegral and the right integral is the power
of the scalar `q` with the exponent `s / 2`, rounded up, for the power `s` of the antipode. -/
theorem right_crossing_right (s t : ℤ) :
    P.twistedCointegral 0 ≫ P.crossing s t ≫ P.twistedIntegral 0 = qPow P.typed ((s + 1) / 2) := by
  have hr : P.typed.rightCointegral ≫ AdditionalLemmas.Hennings.crossing P.typed 0 t =
      P.typed.rightCointegral := by
    rw [← cointegral_zero, cointegral_crossing]
  have h (m j : ℤ) : cointegral P.typed m ≫ AdditionalLemmas.Hennings.crossing P.typed (2 * j) 0 ≫
      P.typed.rightIntegral = qPow P.typed j := by
    rw [cointegral_crossing_two_assoc, scale_comp, cointegral_rightIntegral, scale_unit,
      Category.comp_id]
  have hl : P.typed.rightCointegral ≫ AdditionalLemmas.Hennings.crossing P.typed (-1) 0 =
      cointegral P.typed 1 := by
    have e : P.leftCointegral ≫ AdditionalLemmas.Hennings.crossing P.typed 1 0 =
        P.typed.rightCointegral := by
      rw [AdditionalLemmas.Hennings.crossing_one_zero, P.leftCointegral_antipode]
      rfl
    rw [← e, Category.assoc, crossing_comp_crossing, cointegral_one]
    exact (congrArg _ (crossing_zero_zero P.typed)).trans (Category.comp_id _)
  have h1 : P.twistedCointegral 0 = P.typed.rightCointegral := P.twistedCointegral_zero_eq
  have h2 : P.twistedIntegral 0 = P.typed.rightIntegral := P.twistedIntegral_zero_eq
  rw [h1, h2, crossing_eq_typed]
  obtain ⟨j, rfl | rfl⟩ : ∃ j, s = 2 * j ∨ s = -1 + 2 * j := ⟨(s + 1) / 2, by omega⟩
  · have e : AdditionalLemmas.Hennings.crossing P.typed (2 * j) t =
        AdditionalLemmas.Hennings.crossing P.typed 0 t ≫
          AdditionalLemmas.Hennings.crossing P.typed (2 * j) 0 := by
      rw [crossing_comp_crossing, zero_add, add_zero]
    rw [e, Category.assoc, reassoc_of% hr, ← cointegral_zero, h]
    congr 1
    omega
  · have e : AdditionalLemmas.Hennings.crossing P.typed (-1 + 2 * j) t =
        AdditionalLemmas.Hennings.crossing P.typed 0 t ≫ AdditionalLemmas.Hennings.crossing P.typed (-1) 0 ≫
          AdditionalLemmas.Hennings.crossing P.typed (2 * j) 0 := by
      rw [crossing_comp_crossing, crossing_comp_crossing, zero_add, add_zero, add_zero]
    rw [e, Category.assoc, Category.assoc, reassoc_of% hr, reassoc_of% hl, h]
    congr 1
    omega

end FurtherProofs.KuperbergExponent
