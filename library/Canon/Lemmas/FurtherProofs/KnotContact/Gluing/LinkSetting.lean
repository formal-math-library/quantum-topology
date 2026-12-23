/-
The setting of gluing of a link.
-/
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Retraction
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ChordCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Confined
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SettingRates

/-!
# The setting of gluing of a link

For an admissible structure, a knot and a point with nondegenerate chords, the discs on the cone
over the link are the discs of a setting of gluing.

## Main results

* `KnotContact.IsAdmissible.exists_isGluingSetting`
-/

open Set

namespace KnotContact

open Compactness Gluing

/-- **The setting of gluing of a link.** -/
theorem IsAdmissible.exists_isGluingSetting {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} (hJ : IsAdmissible J) (h : HasMorseLinkChords K p) :
    ∃ N, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ δ, IsGluingSetting (cylindricalTargets J)
      (conormalCone K ∪ fibreCone p) R (chordCylinders (conormalCone K ∪ fibreCone p)) N δ := by
  obtain ⟨N, hN⟩ := exists_isRetraction K h.notMem
  obtain ⟨hJ, R₁, hR₁⟩ := hJ
  obtain ⟨R₂, hR₂⟩ := exists_norm_fst_le K p
  refine ⟨N, max 0 (max R₁ R₂), fun R hR => ?_⟩
  obtain ⟨h₀, hR₁', hR₂'⟩ : 0 ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R := by simpa using hR
  have hR' : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R := fun x hx => (hR₂ x hx).trans hR₂'
  have hL := isLagrangianCone_union h.notMem
  have hfin := finite_chord_union h
  have hnd := Chord.isNondegenerate_union h
  have hs := isSetting_cylindricalTargets hJ hL hR' hfin hnd
  obtain ⟨δ, hδ, hrate⟩ := exists_hasRate hJ hL hnd R
  refine ⟨δ, { hs with
    isConfined := hs.isConfined h₀ hR' fun T hT x hx hx' v => ?_
    isRetraction := hN
    pos := hδ
    hasRate := hrate
    exists_exponent := fun i => ⟨(chordCylinders _).action i / Real.pi, ?_,
      (isConicMap_chordCylinders hJ hL hR' i).map_mul⟩ }⟩
  · rw [hT.1 hx]
    exact hR₁ x hx (hR₁'.trans hx'.le) v
  · have h1 := mul_self_pos.2 (hs.action_ne_zero i)
    rw [div_mul_eq_mul_div]
    positivity

end KnotContact
