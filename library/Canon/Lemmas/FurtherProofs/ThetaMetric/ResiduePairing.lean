/-
The residue pairing for all unitary representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep
import Canon.Lemmas.FurtherProofs.LaszloSection.ResiduePairing
import Canon.Lemmas.FurtherProofs.ThetaMetric.Basic

/-!
# The residue pairing

On the conjugate of the curve of a point of Teichmüller space two matrix functions, holomorphic off
the marked point, have the periods of two skew-Hermitian cocycles of a representation in `SU(N)`,
which may be reducible.  The residue of their expansions is a multiple of the pairing of the
cocycles.

## Main results

* `ThetaMetric.residueForm_eq_relatorPairing`
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection LaszloLoops LaszloRoute QuantumRep.SUn
open FurtherProofs.LaszloSection
open scoped MatrixGroups Real

namespace ThetaMetric

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The residue pairing** of two matrix functions with the periods of two skew-Hermitian cocycles
of a unitary representation. -/
theorem residueForm_eq_relatorPairing (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {ρ : Rep g N}
    {c c' : FreeGroup (Fin g × Fin 2) → Matrix (Fin N) (Fin N) ℂ}
    (hc : ∀ w w', c (w * w') = c w + holonomy ρ w * c w' * star (holonomy ρ w))
    (hc' : ∀ w w', c' (w * w') = c' w + holonomy ρ w * c' w' * star (holonomy ρ w))
    (hs : ∀ w, star (c w) = -c w) (hs' : ∀ w, star (c' w) = -c' w)
    (hr : c (FreeGroup.mk (surfaceWord g)) = 0) (hr' : c' (FreeGroup.mk (surfaceWord g)) = 0)
    {X X' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hX : IsPeriodExpansion h ρ.value (fun x => c (FreeGroup.of x)) X)
    (hX' : IsPeriodExpansion h ρ.value (fun x => c' (FreeGroup.of x)) X') :
    residueForm X X' = -(4 * π * Complex.I) * relatorPairing c c' := by
  have h1 : ρ.value = fun x => (FreeGroup.lift (fun x => ρ.1 (some x)) (.of x)).1 := by
    funext x
    simp [Rep.value]
  rw [h1] at hX hX'
  refine residueForm_eq_sum hg hh (fun A => ?_) hc hc' hs hs' hr hr' hX hX'
  rw [lift_variety]
  simp [specialUnitaryCentre]

end ThetaMetric
