import Canon.MatrixFactorization.Equivariant.Strict
import Canon.OblomkovRozansky.BorelProduct
import Canon.OblomkovRozansky.FreeHilbert

/-!
# The factorization of an equivariant bundle

A representation of `B × T_sc` gives an equivariant bundle on the triples `(X, Y, v)`, and with the
differential zero a factorization of zero.

## Main definitions

* `FurtherTheory.bundleObj`: the factorization.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ (EquivGroup Unit n 1) U) (hρ : IsRationalRep unitFunctions ρ)

/-- The trivial bundle with the action `ρ` on its fibres and the differential zero. -/
def bundleObj : MixedFactorization (freeTripleSpace n) fun _ => 0 :=
  EquivariantFactorization.ofStrict (freeTripleSpace n) _ ρ hρ LinearMap.id (fun _ => rfl)
    (fun _ _ => rfl) (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) fun _ _ => by simp

theorem diff_bundleObj (T : Finset (Root n 1)) : (bundleObj ρ hρ).diff T = 0 := by
  show Forms.single ∅ (0 : (freeTripleSpace n).Point → U →ₗ[ℂ] U) T = 0
  by_cases hT : T = ∅
  · rw [hT, Forms.single_apply_self]
  · rw [Forms.single_apply_ne hT]

theorem isStrict_bundleObj :
    IsStrict (bundleObj ρ hρ).rep (bundleObj ρ hρ).rep 1 (bundleObj ρ hρ).diff := fun h z w => by
  rw [diff_bundleObj]
  exact ((congrArg ((h.2.2.2 : ℂ) ^ (1 : ℤ) • ·) (map_zero (ρ h))).trans (smul_zero _)).symm

end FurtherTheory
