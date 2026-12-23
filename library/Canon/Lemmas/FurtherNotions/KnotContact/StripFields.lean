/-
The symmetry fields of the strip over a segment.
-/
import Canon.KnotContact.InsertedOperator
import Canon.Lemmas.KnotContact.DiameterStrip
import Canon.Lemmas.KnotContact.LinkStrip

/-!
# The symmetry fields of a strip

Along the strip over a segment, for the standard structure, translation in the symplectisation is a
constant in the complex frame, and translation of the domain a multiple of its quotient by the
coordinate.

## Main results

* `KnotContact.frameField_radial_flowStrip`, `KnotContact.frameField_translation_flowStrip`
-/

noncomputable section

namespace KnotContact

open StructureModels (standard)

variable {x : Phase} {L a : ℝ} {S : Set ℂ} {z : ℂ}

/-- The derivative of the strip over a segment. -/
theorem fderivWithin_flowStrip_apply (hz : 0 ≤ z.im) (h0 : z ≠ 0) (u : ℂ) :
    fderivWithin ℝ (flowStrip x L a 0) upperHalf z u =
      ((L / Real.pi * (z⁻¹ * u).im) • x.2,
        (L / Real.pi * (z⁻¹ * u).re) • (flowStrip x L a 0 z).2) := by
  have h1 : HasFDerivAt (flowStrip x L a 0) ((flowLineDeriv x L a (halfLog (z - (0 : ℝ)))).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z - (0 : ℝ))⁻¹).restrictScalars ℝ)) z :=
    (hasFDerivAt_flowLine _).comp z (((hasDerivAt_halfLog (by simpa using hz)
      (by simpa using h0)).comp_sub_const z ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ)
  refine (DFunLike.congr_fun (h1.hasFDerivWithinAt.fderivWithin
    (uniqueDiffWithinAt_upper hz)) u).trans ?_
  refine Prod.ext ?_ ?_ <;> simp [flowLineDeriv, flowStrip, flowLine] <;> module

/-- The covectors along the strip over a segment. -/
private theorem exists_snd_eq (hx : ‖x.2‖ = 1) (ha : 0 < a) :
    ∃ r > 0, (flowStrip x L a 0 z).2 = r • x.2 ∧ ‖(flowStrip x L a 0 z).2‖ = r := by
  have h : 0 < a * Real.exp (L / Real.pi * (halfLog (z - (0 : ℝ))).re) := by positivity
  exact ⟨_, h, rfl, (norm_smul _ _).trans (by rw [hx, mul_one, Real.norm_of_nonneg h.le])⟩

/-- Translation in the symplectisation is constant along the strip over a segment. -/
theorem frameField_radial_flowStrip (hx : ‖x.2‖ = 1) (ha : 0 < a) (hz : z ∈ S) :
    frameField standard (flowStrip x L a 0) S (fun w => (0, (flowStrip x L a 0 w).2)) z =
      fun i => -(x.2 i * Complex.I) := by
  obtain ⟨r, hr, h1, h2⟩ := exists_snd_eq (L := L) (z := z) hx ha
  rw [frameField, if_pos hz, inverse_complexFrame_standard_apply (norm_pos_iff.1 (h2 ▸ hr)), h2, h1]
  funext i
  apply Complex.ext <;> simp
  field_simp

/-- Translation of the domain along the strip over a segment. -/
theorem frameField_translation_flowStrip (hx : ‖x.2‖ = 1) (ha : 0 < a) (hz : z ∈ S)
    (hz' : 0 ≤ z.im) (h0 : z ≠ 0) :
    frameField standard (flowStrip x L a 0) S
        (fun w => fderivWithin ℝ (flowStrip x L a 0) upperHalf w 1) z =
      fun i => ((L / Real.pi : ℝ) * z⁻¹) * -(x.2 i * Complex.I) := by
  obtain ⟨r, hr, h1, h2⟩ := exists_snd_eq (L := L) (z := z) hx ha
  rw [frameField, if_pos hz, inverse_complexFrame_standard_apply (norm_pos_iff.1 (h2 ▸ hr)),
    fderivWithin_flowStrip_apply hz' h0, h2, h1]
  funext i
  apply Complex.ext <;> simp [-Complex.inv_re, -Complex.inv_im, -Complex.ofReal_div]
  field_simp

end KnotContact

end
