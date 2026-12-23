/-
The pentagon phases over the braided autoequivalences of the lines of `ℤ/3`.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.CyclicLines
import Canon.Lemmas.FurtherTheory.FourthInvariant.PhaseCocycle

/-!
# The class of the pentagon phases for the lines of `ℤ/3`

* `FurtherTheory.FourthInvariant.CyclicLines.pullback_eq`: along a lift of `(ℤ/3)²` the class of the
  phases pulls back to that of an explicit cocycle.
* `FurtherTheory.FourthInvariant.CyclicLines.exists_phases_ne_neg`: there are such phases, and their
  class is not its own inverse.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant.CyclicLines

open TensorCat CategoryTheory MonoidalCategory groupCohomology InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- **The class of the phases pulls back to that of an explicit cocycle.** -/
theorem pullback_eq {S : AutSectors lines} {t : S.Identifications} {a : t.Associators}
    {c : (coboundary (BraidedAutGroupoid ℂ lines.carrier) (Additive ℂˣ) 4).ker}
    (hc : ∀ x, AutSectors.IsPhase a x (Additive.toMul (c.1 x)))
    {z : cocycles (trivialUnitsModule.{0, 0} ℂ Plane) 4} (hz : unitsOfCocycle₄ z = phase) :
    kInvariantPullback.{0, 0, 1, 0} lineCocycle.lift (classifyingCohomology.mk c) = π _ 4 z :=
  (LiftRealisation.existsUnique_isFourthObstruction _ lines_hasTrivialMugerCenter).unique
    (AutSectors.isFourthObstruction hc _) (isFourthObstruction_lift hz)

/-- There are phases, and the pullback of their class is not its own inverse. -/
theorem exists_phases_ne_neg :
    ∃ (S : AutSectors lines) (t : S.Identifications) (a : t.Associators)
      (c : (coboundary (BraidedAutGroupoid ℂ lines.carrier) (Additive ℂˣ) 4).ker),
      (∀ x, AutSectors.IsPhase a x (Additive.toMul (c.1 x))) ∧
        kInvariantPullback.{0, 0, 1, 0} lineCocycle.lift (classifyingCohomology.mk c) ≠
          -kInvariantPullback.{0, 0, 1, 0} lineCocycle.lift (classifyingCohomology.mk c) := by
  obtain ⟨S, ⟨t⟩⟩ := AutSectors.exists_identifications lines_hasTrivialMugerCenter
  obtain ⟨a⟩ := t.nonempty_associators
  obtain ⟨c, hc⟩ := AutSectors.exists_cocycle a
  obtain ⟨z, hz⟩ := exists_unitsOfCocycle₄_eq_phase
  exact ⟨S, t, a, c, hc, pullback_eq hc hz ▸ π_ne_neg hz⟩

end FurtherTheory.FourthInvariant.CyclicLines

end
