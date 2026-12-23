import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.TopPower
import Canon.Lemmas.LanglandsSpectral.HK.RootCoordinates

/-!
# Top exterior powers are invertible

The top exterior power of a finite projective module of constant rank has coordinates with the
exchange rule.

## Main results

* `LanglandsSpectral.invertible_topPower`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower

namespace LanglandsSpectral

variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- **The top exterior power is invertible.** -/
theorem invertible_topPower [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n) : Module.Invertible R (⋀[R]^n M) := by
  obtain ⟨r, v, φ, hvφ⟩ := exists_topFrame hM
  exact invertible_of_coordinates (fun s => ιMulti R n (v s))
    (fun s => pairingDual R M n (ιMulti R n (φ s))) hvφ (sum_pairingDual_smul hM v φ hvφ)
    fun _ x y => dual_smul_eq_dual_smul hM _ x y

end LanglandsSpectral
