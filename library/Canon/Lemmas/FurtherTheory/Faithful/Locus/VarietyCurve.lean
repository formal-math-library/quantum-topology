/-
Smooth curves of representations with values in SU(n), reducible ones included.
-/
import Canon.QuantumRep.SUn.Moduli
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth curves of representations

## Main definition

* `FurtherTheory.Faithful.IsSmoothCurve`: the smooth curves of representations, reducible ones
  included.

## Main results

* `FurtherTheory.Faithful.IsSmoothCurve.contDiff_lift`: their values at words are smooth.
-/

open FlatConnection Matrix QuantumRep.SUn
open scoped ContDiff

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- A curve of representations is smooth when the matrices of the generators are. -/
def IsSmoothCurve (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) : Prop :=
  ∀ (x : Fin g × Fin 2) (i j : Fin n), ContDiff ℝ ∞ fun t => ((γ t).1 (some x)).1 i j

/-- The values of a smooth curve of representations at a word are smooth. -/
theorem IsSmoothCurve.contDiff_lift
    {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)} (hγ : IsSmoothCurve γ)
    (w : FreeGroup (Option (Fin g × Fin 2))) (i j : Fin n) :
    ContDiff ℝ ∞ fun t => (FreeGroup.lift (γ t).1 w).1 i j := by
  have hof : ∀ (o : Option (Fin g × Fin 2)) (i j : Fin n), ContDiff ℝ ∞ fun t => ((γ t).1 o).1 i j
    | none, i, j => by
      simp only [(γ _).2.2]
      exact contDiff_const
    | some x, i, j => hγ x i j
  induction w using FreeGroup.induction_on generalizing i j with
  | C1 => simpa using contDiff_const
  | of o => simpa using hof o i j
  | inv_of o h =>
    simp only [map_inv, FreeGroup.lift_apply_of]
    exact (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp (hof o j i)
  | mul v w hv hw =>
    simp only [map_mul, Submonoid.coe_mul, mul_apply]
    exact ContDiff.sum fun k _ => (hv i k).mul (hw k j)

end FurtherTheory.Faithful
