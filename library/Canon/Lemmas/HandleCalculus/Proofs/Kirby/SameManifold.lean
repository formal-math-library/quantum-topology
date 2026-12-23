/-
One diagram, one manifold, and diagrams related by moves.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.IsotopyClosed
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.BirthNode
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.Main
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Capping
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Slide
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Extending.Proved
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Main

/-!
# Diagrams related by moves present one manifold

Slides and births are seen on the levels of nodes and these levels determine the manifold, so
closed diagrams related by moves, once capped, present diffeomorphic manifolds.

## Main results

* `HandleCalculus.diffeomorphic_of_presents`: one diagram, one manifold.
* `HandleCalculus.diffeomorphic_of_moveEquivalent`: related diagrams, one manifold.
-/

open Canon (IsMorseFunction)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- **One diagram, one manifold**: manifolds presented by one diagram are diffeomorphic. -/
theorem diffeomorphic_of_presents {D : KirbyDiagram}
    {X X' : Manifold.OrientedManifold.{0} (𝓡 4)} (h : D.Presents X.carrier X.orientation)
    (h' : D.Presents X'.carrier X'.orientation) :
    X.orientation.Diffeomorphic X'.orientation := by
  have := h.compactSpace
  have := h.connectedSpace
  have := h'.compactSpace
  have := h'.connectedSpace
  obtain ⟨f, N, hf, hN, hD⟩ := exists_reading_of_presents h
  obtain ⟨f', N', hf', hN', hD'⟩ := exists_reading_of_presents h'
  exact diffeomorphic_of_areSlideRelated boundaryMapsExtend hf hN hf' hN'
    (areSlideRelated_of_isIsotopic hN.isRegular hN'.isRegular hD hD'
      (KirbyDiagram.isIsotopic_refl D))

/-- **Moves keep the manifold**: closed diagrams related by moves present diffeomorphic
manifolds. -/
theorem diffeomorphic_of_moveEquivalent {D D' : KirbyDiagram}
    (hDD' : KirbyDiagram.MoveEquivalent D D')
    {X X' : Manifold.OrientedManifold.{0} (𝓡 4)} (h : D.Presents X.carrier X.orientation)
    (h' : D'.Presents X'.carrier X'.orientation) :
    X.orientation.Diffeomorphic X'.orientation := by
  suffices key : (D.IsClosed ↔ D'.IsClosed) ∧ ∀ X X' : Manifold.OrientedManifold.{0} (𝓡 4),
      D.Presents X.carrier X.orientation → D'.Presents X'.carrier X'.orientation →
        X.orientation.Diffeomorphic X'.orientation from key.2 X X' h h'
  clear h h'
  induction hDD' with
  | refl A => exact ⟨Iff.rfl, fun X X' h h' => diffeomorphic_of_presents h h'⟩
  | symm A B _ ih =>
    exact ⟨ih.1.symm, fun X X' h h' => (ih.2 X' X h' h).elim
      fun φ hφ => ⟨φ.symm, hφ.diffeomorph_symm⟩⟩
  | trans A B C _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun X X' h h' => ?_⟩
    obtain ⟨Y, -, -, hY⟩ := KirbyDiagram.exists_capping (ih.1.1 (isClosed_of_presents h))
    exact (ih.2 X Y h hY).elim fun φ hφ => (ih'.2 Y X' hY h').elim
      fun ψ hψ => ⟨φ.trans ψ, hφ.diffeomorph_trans hψ⟩
  | rel A B hAB =>
    rcases hAB with hi | hmove
    · exact ⟨KirbyDiagram.isClosed_iff_of_isIsotopic hi,
        fun X X' h h' => diffeomorphic_of_presents h (h'.of_isIsotopic hi)⟩
    refine ⟨isClosed_iff_of_move hmove, fun X X' h h' => ?_⟩
    have := h.compactSpace
    have := h.connectedSpace
    have := h'.compactSpace
    have := h'.connectedSpace
    obtain ⟨f, N, hf, hN, hA⟩ := exists_reading_of_presents h
    obtain ⟨f', N', hf', hN', hB⟩ := exists_reading_of_presents h'
    rcases hmove with hs | hb
    · exact diffeomorphic_of_areSlideRelated boundaryMapsExtend hf hN hf' hN'
        (areSlideRelated_of_isSlide hN.isRegular hN'.isRegular hA hB hs)
    · obtain ⟨f₂, N₂, hf₂, hN₂, hrel⟩ :=
        exists_birth_node (o' := X'.orientation) hf hN hA hb
      exact diffeomorphic_of_areSlideRelated boundaryMapsExtend hf₂ hN₂ hf' hN'
        (hrel f' N' hf' hN' hB)

end HandleCalculus

end
