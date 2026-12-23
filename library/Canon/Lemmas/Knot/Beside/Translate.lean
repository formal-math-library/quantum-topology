/-
Translated frames, and planar isotopies beside still frames.
-/
import Canon.Lemmas.Knot.Cobordism.TranslationTrack
import Canon.Lemmas.Knot.Beside.Move
import Canon.Lemmas.Knot.Beside.Step

/-!
# Translations of frames, and planar isotopies side by side

A translation of a frame is swept out by a planar isotopy.  A planar isotopy stays one beside a
still frame over whose diagram it does not pass.

## Main results

* `Knot.Frame.exists_isPlanarIsotopy_translate`;
* `Knot.IsPlanarIsotopy.beside`.
-/

open scoped Manifold ContDiff Topology
open Set Diagram

noncomputable section

namespace Knot

variable {X P W : Σ Q : PD, Q.Orientation}

theorem spaceMove_zero_eq (v x : EuclideanSpace ℝ (Fin 3)) : spaceMove 0 v x = x + v := by
  ext i
  fin_cases i <;> simp [spaceMove, Lasagna.GlTwo.turn]

/-- The straight track from a frame to a translate of it is a planar isotopy. -/
theorem Frame.exists_isPlanarIsotopy_translate (F : Frame X) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ I : LinkCobordism F.link (F.move 0 v).link,
      (∀ x t, (x, t) ∈ I.carrier ↔
        x - LinkCobordism.trackProfile t • v ∈ F.link.carrier) ∧
        IsPlanarIsotopy F (F.move 0 v) I := by
  have key : ∀ L', F.link.translate v = L' → ∃ I : LinkCobordism F.link L', ∀ x t,
      (x, t) ∈ I.carrier ↔ x - LinkCobordism.trackProfile t • v ∈ F.link.carrier := by
    rintro L' rfl
    exact ⟨LinkCobordism.translationTrack F.link v, fun x t =>
      LinkCobordism.mem_translationTrack_carrier ..⟩
  obtain ⟨I, hI⟩ := key (F.link.move 0 v) (Link.ext fun i t => by
    rw [Link.translate_apply, Link.move_apply, spaceMove_zero_eq])
  refine ⟨I, hI, F.isPlanarIsotopy_move 0 v (a := fun _ => 0)
    (b := fun t => LinkCobordism.trackProfile t • v) contDiff_const
    (LinkCobordism.contDiff_trackProfile.smul contDiff_const) rfl
    (by simp [LinkCobordism.trackProfile_of_le]) rfl
    (by simp [LinkCobordism.trackProfile_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]) I
    fun t _ x => ?_⟩
  rw [hI]
  constructor
  · exact fun h => ⟨_, h, by rw [spaceMove_zero_eq, sub_add_cancel]⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [spaceMove_zero_eq, add_sub_cancel_right]

/-- A planar isotopy with a still frame beside it, over whose diagram it never passes. -/
theorem IsPlanarIsotopy.beside {F F' : Frame X} {I : LinkCobordism F.link F'.link}
    (hI : IsPlanarIsotopy F F' I) (u : CodeUnion X P W) {Z : Frame P}
    (hF : F.diagram.Apart Z.diagram) (hF' : F'.diagram.Apart Z.diagram)
    (hE : I.AvoidsLink Z.link)
    (hsep : ∀ p ∈ I.carrier, ∀ j θ, vertProj p.1 ≠ Z.diagram j θ) :
    IsPlanarIsotopy (F.beside u Z hF) (F'.beside u Z hF') (I.beside Z.link hE) := by
  have := IsIsotopyStep.beside hI u u hF hF' hE hsep
  rwa [MovieStep.beside_id] at this

end Knot

end
