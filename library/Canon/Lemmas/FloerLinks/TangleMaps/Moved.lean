/-
Tangle maps moved by affine maps.
-/
import Canon.Lemmas.FloerLinks.Moved.Moves
import Canon.Lemmas.FloerLinks.TangleMaps.Basic

/-!
# Moved tangle maps

An oriented affine map of the plane takes a tangle map in a disc to a tangle map in the moved disc.

* `FloerLinks.TangleMaps.IsTangleMap.moved`: the statement.
-/

noncomputable section

open GlFoam FoamCat

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- **Tangle maps go to tangle maps in the moved disc.** -/
theorem IsTangleMap.moved {f : GradedChainMap N D D' d} (h : IsTangleMap U m f)
    (A : OrientedAffine) : IsTangleMap (A.map '' U) m (A.chainMap f) := by
  obtain ⟨hag, tf, hf, ht⟩ := h
  refine ⟨A.agreeOutside_diagram hag, A.terms tf, A.isLocalMapWith_chainMap hf, ?_⟩
  intro E E' m' hag' hs hs'
  obtain ⟨F, rfl⟩ : ∃ F, A.diagram F = E := ⟨A.symm.diagram E, A.diagram_diagram_symm E⟩
  obtain ⟨F', rfl⟩ : ∃ F', A.diagram F' = E' := ⟨A.symm.diagram E', A.diagram_diagram_symm E'⟩
  have hU : A.symm.map '' (A.map '' U) = U := by
    rw [Set.image_image]
    simp only [OrientedAffine.symm, AffineEquiv.symm_apply_apply, Set.image_id']
  have h₁ := A.symm.agreeOutside_diagram hag'
  have h₂ := A.symm.sameInside_diagram hs
  have h₃ := A.symm.sameInside_diagram hs'
  rw [hU, A.diagram_symm_diagram, A.diagram_symm_diagram] at h₁ h₂ h₃
  obtain ⟨g, hg⟩ := ht F F' m' h₁ h₂ h₃
  exact ⟨A.chainMap g, A.isLocalMapWith_chainMap hg⟩

end FloerLinks.TangleMaps

end
