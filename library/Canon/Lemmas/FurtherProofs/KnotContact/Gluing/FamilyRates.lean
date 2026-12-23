/-
One exponent for a family of cylindrical structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Rates

/-!
# Rates for a family

If there are finitely many chords, all of them nondegenerate, then the curves for all members of a
family of cylindrical structures tend to the cylinders over the chords with one exponent.

## Main results

* `KnotContact.Gluing.exists_hasRate_family`
-/

open Set

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone Chord chordCylinders punctured)

/-- **Rates for a family.**  Curves for the members of a family of cylindrical structures tend to
the cylinders over nondegenerate chords with one exponent. -/
theorem exists_hasRate_family {𝒯 : Set Target} {L : Set Phase} (h𝒯 : IsFamily 𝒯)
    (hc : ∀ T ∈ 𝒯, IsCylindrical T.acs ∧ EqOn T.weight (fun x => ‖x.2‖⁻¹) punctured)
    (hL : IsLagrangianCone L) [Finite (Chord L)] (hnd : ∀ c : Chord L, c.IsNondegenerate) (R : ℝ) :
    ∃ δ > 0, HasRate 𝒯 L R (chordCylinders L) δ := by
  choose r hr using fun i : Chord L × Bool => h𝒯.exists_isNeckSetting
    (fun T hT => ⟨T.acs, (hc T hT).1, fun _ _ => rfl, (hc T hT).2⟩) hL (hnd i.1) R
  cases isEmpty_or_nonempty (Chord L)
  · exact ⟨1, one_pos, fun T _ i => isEmptyElim i.1⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min r
    exact ⟨r i / 96, div_pos (hr i).pos (by norm_num), hasRate_iff.2 fun T hT j =>
      ((hr j).isRate hT).mono (div_le_div_of_nonneg_right (hi j) (by norm_num))⟩

end KnotContact.Gluing

end
