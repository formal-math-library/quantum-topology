/-
Homeomorphisms of a disc with holes which fix its lower half.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StarsBelow

/-!
# The upper half of a disc with holes

The upper half of a standard disc with holes lies in an open disc in it.  So the Alexander trick
applies to the homeomorphisms which fix the lower half.

## Main result

* `FurtherTheorems.MaximalMarkings.IsRowDisc.isotopicThrough_of_lower`
-/

open Metric Set Surface.Planar
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {R : ℝ} {a : Finset ℂ}

/-- The upper half of a disc with holes lies in a disc in it. -/
theorem IsRowDisc.exists_upperCell (h : IsRowDisc R a) :
    ∃ T : ℂ ≃ₜ ℂ, T '' ball 0 1 ⊆ openHoledDisc R a ∧
      openHoledDisc R a ∩ {z | 0 ≤ z.im} ⊆ T '' ball 0 1 := by
  obtain ⟨T, hT, hT', -⟩ := exists_lowerCell h
  have hc : ∀ z : ℂ, z ∈ openHoledDisc R a → conj z ∈ openHoledDisc R a := fun z hz => by
    rw [mem_openHoledDisc_iff] at hz ⊢
    refine ⟨(Complex.norm_conj z).symm ▸ hz.1, fun w hw => ?_⟩
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, Complex.conj_eq_iff_im.2 (h.mem w hw).1]
    exact hz.2 w hw
  refine ⟨T.trans Complex.conjLIE.toHomeomorph, ?_, fun z hz => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hc _ (hT (mem_image_of_mem T hw))
  · obtain ⟨w, hw, e⟩ := hT' ⟨hc z hz.1, by simpa using hz.2⟩
    exact ⟨w, hw, by simp [e]⟩

/-- **The Alexander trick above the axis.**  A homeomorphism which moves only points of a disc with
a row of holes above the axis is isotopic to the identity in this disc. -/
theorem IsRowDisc.isotopicThrough_of_lower (h : IsRowDisc R a) {u : ℂ ≃ₜ ℂ}
    (hu : ∀ z ∉ openHoledDisc R a, u z = z) (hl : ∀ z : ℂ, z.im ≤ 0 → u z = z) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) u 1 := by
  obtain ⟨T, hT, hT'⟩ := h.exists_upperCell
  refine isotopicThrough_of_ball hT fun z hz => ?_
  by_contra hne
  exact hz (hT' ⟨by_contra fun h => hne (hu z h), (not_le.1 fun h => hne (hl z h)).le⟩)

end FurtherTheorems.MaximalMarkings
