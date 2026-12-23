import Canon.Lemmas.HeegaardFloer.Involutive.LocalMap
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star

/-!
# Local maps both ways

Local maps both ways between two complexes with involutions, whose degrees are the shifts of the
gradings, make the lower and the upper correction terms agree.

## Main results

* `FurtherProofs.InvolutiveCobordism.eq_of_isLocalMap`: the terms agree.
-/

open scoped Polynomial LaurentPolynomial
open HeegaardFloer

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {B B' : Type*}

/-- Local maps both ways, of the degrees of the shifts, make both correction terms agree. -/
theorem eq_of_isLocalMap {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}
    {U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)} {gr : B → ℤ} {gr' : B' → ℤ} {t t' : ℤ}
    {f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {g L : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
    (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι) (hιU' : Commute U' ι')
    (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι') (hδ : δ * δ = 0) (hδ' : δ' * δ' = 0)
    (hf : Involutive.LocalMap.IsLocalMap U δ ι gr U' δ' ι' gr' t f K)
    (hg : Involutive.LocalMap.IsLocalMap U' δ' ι' gr' U δ ι gr t' g L)
    {c c' : ℚ} (hc : c = c' + t) (hc' : c' = c + t') :
    (∀ d d', Involutive.IsLowerCorrectionTerm U δ gr ι c d →
      Involutive.IsLowerCorrectionTerm U' δ' gr' ι' c' d' → d = d') ∧
    ∀ d d', Involutive.IsUpperCorrectionTerm U δ gr ι c d →
      Involutive.IsUpperCorrectionTerm U' δ' gr' ι' c' d' → d = d' := by
  constructor
  · intro d d' hd hd'
    have h₁ := Involutive.LocalMap.lowerCorrectionTerm_le hU hU' hιU hιU' hιδ hιδ' hδ' hf hd hd'
    have h₂ := Involutive.LocalMap.lowerCorrectionTerm_le hU' hU hιU' hιU hιδ' hιδ hδ hg hd' hd
    linarith
  · intro d d' hd hd'
    have h₁ := Involutive.LocalMap.upperCorrectionTerm_le hU hU' hιU hιU' hιδ hιδ' hδ' hf hd hd'
    have h₂ := Involutive.LocalMap.upperCorrectionTerm_le hU' hU hιU' hιU hιδ' hιδ hδ hg hd' hd
    linarith

/-- A flavour with the levels of the minus one is the minus one. -/
theorem eq_minus {f : Flavour} (hf : f.levels = Set.Iio 0) : f = Flavour.minus := by
  obtain ⟨L, hL⟩ := f
  subst hf
  rfl

end FurtherProofs.InvolutiveCobordism
