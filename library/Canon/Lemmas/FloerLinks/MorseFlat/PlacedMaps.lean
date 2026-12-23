/-
Flat maps moved by affine maps of the plane.
-/
import Canon.Lemmas.FloerLinks.Moved.Moves

/-!
# Moved flat maps

An orientation preserving affine map of the plane takes the flat map of a piece to the flat map
of the moved piece.

## Main results

* `FloerLinks.MorseFlat.isFlatMap_chainMap`: moved flat maps are flat.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (A : OrientedAffine) {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)}
  {T : LocalTerm N} {f : GradedChainMap N D D' d}

/-- **Moved flat maps are flat.** -/
theorem isFlatMap_chainMap (h : IsFlatMap U T f) :
    IsFlatMap (A.map '' U) (A.term T) (A.chainMap f) := by
  obtain ⟨m, hag, h₁, h₂, hc, hd, hth, hf⟩ := h
  refine ⟨m, A.agreeOutside_diagram hag, h₁, h₂, hc, show T.dots.map _ = [] by rw [hd]; rfl,
    fun p hp => ?_, A.forall_state.2 fun r => A.forall_state.2 fun r' => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := hp
    exact hth q hq
  · refine A.component_ext fun x => ?_
    rw [A.component_chainMap, (hf r r').1 hs]
    simp
  · obtain ⟨W, hW, hfW⟩ := (hf r r').2 hs
    refine ⟨A.foam (A.isRenaming_resolution D r) (A.isRenaming_resolution D' r') W,
      A.isRealizedBy_term _ _ hW, A.component_ext fun x => ?_⟩
    rw [A.component_chainMap, hfW, A.foamMap_foam]

end FloerLinks.MorseFlat

end
