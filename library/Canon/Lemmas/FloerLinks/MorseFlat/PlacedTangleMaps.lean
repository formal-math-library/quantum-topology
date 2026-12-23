/-
Tangle maps moved by affine maps of the plane.
-/
import Canon.Lemmas.FloerLinks.Moved.Moves
import Canon.Lemmas.FloerLinks.TangleMaps.Basic

/-!
# Moved tangle maps

An orientation preserving affine map of the plane takes a tangle map in a disc to one in the
image disc.

## Main results

* `FloerLinks.MorseFlat.isTangleMap_chainMap`: moved tangle maps are tangle maps.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (A : OrientedAffine) {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {m : ℕ}
  {f : GradedChainMap N D D' d}

/-- **Moved tangle maps are tangle maps.** -/
theorem isTangleMap_chainMap (h : TangleMaps.IsTangleMap U m f) :
    TangleMaps.IsTangleMap (A.map '' U) m (A.chainMap f) := by
  obtain ⟨hag, tf, hf, ht⟩ := h
  refine ⟨A.agreeOutside_diagram hag, A.terms tf, A.isLocalMapWith_chainMap hf,
    fun E E' m' hA hs hs' => ?_⟩
  obtain ⟨F, rfl⟩ : ∃ F, A.diagram F = E := ⟨A.symm.diagram E, A.diagram_diagram_symm E⟩
  obtain ⟨F', rfl⟩ : ∃ F', A.diagram F' = E' := ⟨A.symm.diagram E', A.diagram_diagram_symm E'⟩
  have hU : A.symm.map '' (A.map '' U) = U := by
    rw [image_image]
    simp only [OrientedAffine.symm, AffineEquiv.symm_apply_apply, image_id']
  have h₁ := A.symm.agreeOutside_diagram hA
  have h₂ := A.symm.sameInside_diagram hs
  have h₃ := A.symm.sameInside_diagram hs'
  rw [hU, A.diagram_symm_diagram, A.diagram_symm_diagram] at h₁ h₂ h₃
  obtain ⟨g, hg⟩ := ht F F' m' h₁ h₂ h₃
  exact ⟨A.chainMap g, A.isLocalMapWith_chainMap hg⟩

end FloerLinks.MorseFlat

end
