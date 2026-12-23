/-
One exponent of convergence for given constants.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Rates

/-!
# One exponent for given constants

The exponent with which curves for a cylindrical structure tend to the cylinders over nondegenerate
chords depends only on the constants of the structure and of the chord.

## Main results

* `KnotContact.Gluing.exists_isRate_of_isControlled`.
-/

noncomputable section

namespace KnotContact.Gluing

open Compactness

/-- **One exponent for given constants.**  Curves for a cylindrical structure tend to the cylinders
over nondegenerate chords with an exponent that depends only on the constants of the structure and
of the chord. -/
theorem exists_isRate_of_isControlled {C ε c R : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ δ > 0, ∀ (J : Phase → Phase →L[ℝ] Phase) (L : Set Phase), IsCylindrical J →
      IsContactBound J R c → IsLagrangianCone L → ∀ i : Chord L × Bool, i.1.IsControlled C ε →
        ∀ T ∈ cylindricalTargets J, IsRate T L R ((chordCylinders L).map i) δ := by
  rcases lt_or_ge C 0 with hC | hC
  · exact ⟨1, one_pos, fun J L _ _ _ i hi => absurd hi.nonneg hC.not_ge⟩
  obtain ⟨r, hr, h⟩ := exists_isNeckSetting hC hε hc
  exact ⟨r / 96, by positivity, fun J L hJ hJc hL i hi T hT =>
    (h (cylindricalTargets J) L R i (isFamily_cylindricalTargets hJ) hL hi fun T hT =>
      ⟨J, hJ, hT, hJc⟩).isRate hT⟩

end KnotContact.Gluing
