/-
The setting of compactness for thin knots and structures near that of the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilySetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OntoWithVariations
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Cylindrical
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.KnotFamily

/-!
# The setting of the model

Structures that tend to that of the quadric form one setting of compactness with it, for each knot
with nondegenerate chords near the origin.

## Main results

* `KnotContact.Thin.isCylindrical_modelStructure`, `KnotContact.Thin.modelStructure_apply`: the
  model is cylindrical, and it is the standard structure far away.
* `KnotContact.Thin.isSetting_of_tendsto`: the setting.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

open Compactness

/-- The model is cylindrical. -/
theorem isCylindrical_modelStructure : IsCylindrical modelStructure :=
  isCylindrical_quadricStructure (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_norm_sq ℝ))) fun _ =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Far away the model is the standard structure. -/
theorem modelStructure_apply {x : Phase} (hx : x.2 ≠ 0) (h : 3 ≤ ‖x.1‖) (v : Phase) :
    modelStructure x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)) :=
  quadricStructure_apply_of_eq_zero hx (Real.smoothTransition.zero_of_nonpos (by nlinarith)) v

variable {K : SpaceKnot}

/-- The setting of compactness for structures that tend to the model. -/
theorem isSetting_of_tendsto (hK : HasMorseChords K) (hR : ∀ x ∈ conormalCone K, ‖x.1‖ ≤ 3)
    {J : ℕ → Phase → Phase →L[ℝ] Phase} (hJ : StructureTendsto 3 J modelStructure)
    (hJn : ∀ l, IsCylindrical (J l)) :
    IsSetting {T | T ∈ cylindricalTargets modelStructure ∨ ∃ l, T ∈ cylindricalTargets (J l)}
      (conormalCone K) 3 (chordCylinders (conormalCone K)) := by
  refine (hJ.isFamily hJn isCylindrical_modelStructure).isSetting ?_
    ⟨⟨modelStructure, fun x => ‖x.2‖⁻¹⟩, Or.inl ⟨eqOn_refl _ _, eqOn_refl _ _⟩⟩
    (isLagrangianCone_conormalCone K) hR (finite_chord hK) (Chord.isNondegenerate hK)
  rintro T (hT | ⟨n, hT⟩)
  exacts [⟨isCylindrical_modelStructure.congr hT.1, hT.2⟩, ⟨(hJn n).congr hT.1, hT.2⟩]

end KnotContact.Thin

end
