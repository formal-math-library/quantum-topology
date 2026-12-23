/-
The correction terms are invariant under involutive equivalences.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Equivalence
import Canon.Lemmas.HeegaardFloer.Involutive.LocalEquivalence

/-!
# Invariance of the correction terms

A homotopy equivalence of complexes commuting with the maps `ι` up to homotopy is a local map in
both directions, so the three correction terms, for shifts that differ by its degree, agree.

## Main results

* `HeegaardFloer.Involutive.IsInvolutiveEquivalence.lowerCorrectionTerm_iff`,
  `HeegaardFloer.Involutive.IsInvolutiveEquivalence.upperCorrectionTerm_iff`,
  `HeegaardFloer.Involutive.IsInvolutiveEquivalence.correctionTerm_iff`.
-/

open KnotFloer (IsHomogeneous)

namespace HeegaardFloer.Involutive.IsInvolutiveEquivalence

open LocalMap

variable {B B' : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
  {gr : B → ℤ} {gr' : B' → ℤ} {s : ℤ} {f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
  {g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} {h : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {h' : Module.End (ZMod 2) (B' →₀ ZMod 2)}

/-- An involutive equivalence is a local map. -/
theorem isLocalMap (hU : Commute U δ)
    (e : IsInvolutiveEquivalence U δ ι gr U' δ' ι' gr' s f g h h' K) :
    IsLocalMap U δ ι gr U' δ' ι' gr' s f K :=
  IsLocalMap.of_homotopyEquiv hU e.map_U e.homotopy_U e.map_δ e.inv_U e.inv_δ e.homotopy
    e.homogeneous e.homogeneous_homotopy e.left_inv e.right_inv

/-- The correction term is invariant under an involutive equivalence. -/
theorem correctionTerm_iff (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι')
    (hι : IsHomogeneous gr gr 0 ι) (hι' : IsHomogeneous gr' gr' 0 ι')
    (e : IsInvolutiveEquivalence U δ ι gr U' δ' ι' gr' s f g h h' K) {c c' d : ℚ}
    (hc : c = c' + s) :
    IsCorrectionTerm U δ gr c d ↔ IsCorrectionTerm U' δ' gr' c' d :=
  LocalMap.correctionTerm_iff hU hU' e.map_U e.map_δ e.inv_U e.inv_δ e.homogeneous
    e.homogeneous_inv (e.isLocalMap hU).injective
    ((e.symm hιU hιU' hιδ hιδ' hι hι').isLocalMap hU').injective hc

/-- The lower correction term is invariant under an involutive equivalence. -/
theorem lowerCorrectionTerm_iff (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι') (hδ : δ * δ = 0)
    (hδ' : δ' * δ' = 0) (hι : IsHomogeneous gr gr 0 ι) (hι' : IsHomogeneous gr' gr' 0 ι')
    (e : IsInvolutiveEquivalence U δ ι gr U' δ' ι' gr' s f g h h' K) {c c' d : ℚ}
    (hc : c = c' + s) :
    IsLowerCorrectionTerm U δ gr ι c d ↔ IsLowerCorrectionTerm U' δ' gr' ι' c' d :=
  LocalMap.lowerCorrectionTerm_iff hU hU' hιU hιU' hιδ hιδ' hδ hδ' (e.isLocalMap hU)
    ((e.symm hιU hιU' hιδ hιδ' hι hι').isLocalMap hU') hc

/-- The upper correction term is invariant under an involutive equivalence. -/
theorem upperCorrectionTerm_iff (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι') (hδ : δ * δ = 0)
    (hδ' : δ' * δ' = 0) (hι : IsHomogeneous gr gr 0 ι) (hι' : IsHomogeneous gr' gr' 0 ι')
    (e : IsInvolutiveEquivalence U δ ι gr U' δ' ι' gr' s f g h h' K) {c c' d : ℚ}
    (hc : c = c' + s) :
    IsUpperCorrectionTerm U δ gr ι c d ↔ IsUpperCorrectionTerm U' δ' gr' ι' c' d :=
  LocalMap.upperCorrectionTerm_iff hU hU' hιU hιU' hιδ hιδ' hδ hδ' (e.isLocalMap hU)
    ((e.symm hιU hιU' hιδ hιδ' hι hι').isLocalMap hU') hc

end HeegaardFloer.Involutive.IsInvolutiveEquivalence
