/-
Capping operators for two almost complex structures.
-/
import Canon.Lemmas.KnotContact.LagrangianForms
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Problem

/-!
# Capping operators for two structures

A capping operator of a chord sees the almost complex structure along the cylinder over the chord
alone, to first order.

## Main result

* `KnotContact.FramedCapping.exists_toEndOperator_eq`
-/

open Set Complex

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J J' : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

/-- **If two structures agree to first order along the cylinder over a chord, then its capping
operators for one of them serve the other one.** -/
theorem FramedCapping.exists_toEndOperator_eq (C : FramedCapping J c) (hJ' : IsCylindrical J')
    (h : ∀ w ∈ endStrip, J' (chordCylinder c w) = J (chordCylinder c w) ∧
      fderiv ℝ J' (chordCylinder c w) = fderiv ℝ J (chordCylinder c w)) :
    ∃ C' : FramedCapping J' c, C'.toEndOperator = C.toEndOperator := by
  have h0 : J' c.start = J c.start := by
    have := (h 0 ⟨by simp, by simpa using Real.pi_pos.le⟩).1
    simpa [chordCylinder] using this
  have h1 : J' c.finish = J c.finish := by
    have := (h (Real.pi * I) ⟨by simpa using Real.pi_pos.le, by simp⟩).1
    simpa [chordCylinder, ReebChord.finish, reebFlow, Real.pi_ne_zero] using this
  have hf {x : Phase} (hx : J' x = J x) : complexFrame J' x = complexFrame J x := by
    simp only [complexFrame, hx]
  have hp {w : ℂ} (hw : w ∈ endStrip) : linearPotential J' (chordCylinder c) endStrip w =
      linearPotential J (chordCylinder c) endStrip w := by
    have h2 : EqOn (fun w => complexFrame J' (chordCylinder c w))
        (fun w => complexFrame J (chordCylinder c w)) endStrip := fun w hw => hf (h w hw).1
    simp only [linearPotential, hf (h w hw).1, (h w hw).1, (h w hw).2,
      fderivWithin_congr h2 (h2 hw)]
  have hr : radialVector J' c = radialVector J c := by simp only [radialVector, hf h0]
  refine ⟨FurtherNotions.ConormalCaps.framedCapping C.frame C.potential C.forms C.contDiff_frame
    C.totallyReal C.contDiffOn_potential hJ' ?_ (hr ▸ C.isFraming), rfl⟩
  obtain ⟨R, h2, h3, h4⟩ := C.static
  refine ⟨R, fun s hs => ?_, fun s hs => ?_, fun z hz hR v => ?_⟩
  · rw [h2 s hs, coneCondition, coneCondition, hf h0]
  · rw [h3 s hs, coneCondition, coneCondition, hf h1]
  · rw [h4 z hz hR, hp ⟨by simpa using arg_nonneg_iff.2 hz, by simpa using arg_le_pi z⟩]

end KnotContact

end
