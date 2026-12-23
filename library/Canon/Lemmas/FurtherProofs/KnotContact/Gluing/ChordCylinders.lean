/-
The cylinders over chords as maps of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Neck
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.CentredEnd

/-!
# Cylinders over chords

## Main results

* `KnotContact.Gluing.isConicMap_chordCylinders`: their covectors grow like a power of the radius.
* `KnotContact.LinkChord.exists_isBoundedMap`: they are bounded maps.
-/

open Set

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R : ℝ}

theorem Gluing.isConicMap_chordCylinders (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) (i : Chord L × Bool) :
    IsConicMap L ((chordCylinders L).map i) ((chordCylinders L).action i / Real.pi) := by
  have h := isBoundedCurve_chordCylinders (T := ⟨J, fun x => ‖x.2‖⁻¹⟩) hJ hL hR i
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨h.contDiffOn.mono fun z hz => ⟨hz.2, hz.1⟩, fun z hz h0 => h.mapsTo ⟨h0, hz⟩,
    fun s hs => h.boundary ⟨by simpa using hs, by simp [frontier_upperHalf]⟩,
    fun t ht z _ h0 => ?_⟩
  rw [chordCylinders_map, chordCylinders_map, flowStrip_mul _ _ ht h0]

/-- The cylinder over a chord is a bounded map. -/
theorem LinkChord.exists_isBoundedMap (hJ : IsCylindrical J) (hp : ∀ s, K 0 s ≠ p)
    (c : LinkChord K p) :
    ∃ C, IsBoundedMap (conormalCone K ∪ fibreCone p) {0} C
      fun z => c.cylinder false (halfLog z) := by
  obtain ⟨R, hR⟩ := exists_norm_fst_le K p
  have h := Gluing.isConicMap_chordCylinders hJ (isLagrangianCone_union hp) hR
    (Chord.ofLinkChord c, false)
  obtain ⟨C, hC⟩ := h.exists_bound
  have h1 {z : ℂ} (hz : z ∈ upperHalf \ (({0} : Finset ℂ) : Set ℂ)) : z ∈ upperHalf ∧ z ≠ 0 := by
    simpa using hz
  refine ⟨C, h.contDiffOn.mono fun z hz => h1 hz, fun z hz => h.fibre_ne_zero z (h1 hz).1 (h1 hz).2,
    fun z hz => (hC z (h1 hz).1 (h1 hz).2).1, fun z hz => ?_,
    fun s hs => h.boundary s (by simpa using hs)⟩
  rw [ScaledHalfPlane.scale_singleton, sub_zero]
  exact (hC z (h1 hz).1 (h1 hz).2).2

end KnotContact

end
