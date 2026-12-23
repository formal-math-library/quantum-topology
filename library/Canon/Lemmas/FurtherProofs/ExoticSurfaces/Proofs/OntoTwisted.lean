/-
A cobordism from a twisted fused knot to the knot of Hayden and Sundberg that is rationally onto.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ChosenDiagrams
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.DottedKnot
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.SaddleTube

/-!
# A cobordism from the twisted fused knots

A saddle leads from the fused knot with `g` turns at its first two rings to a torus knot beside the
knot `J` of Hayden and Sundberg, and the torus knot bounds a surface of genus `g`.  Capped with this
surface the saddle is a cobordism of genus `g` to `J`, which is rationally onto.

## Main result

* `FurtherProofs.ExoticSurfaces.exists_isRationallyOnto_twisted`.
-/

noncomputable section

open AlgebraicTopology ClarkMorrisonWalker FarFloer.HaydenSundberg Knot Lasagna.GlTwo
open Knot.HaydenSundberg FurtherProofs.HaydenSundberg
open scoped Manifold

namespace FurtherProofs.ExoticSurfaces

/-- The last of five cobordisms, brought to the front of the brackets. -/
theorem isotopicB_stack_assoc {n₀ n₁ n₂ n₃ n₄ n₅ : ℕ} {L₀ : Link (𝓡 3) R3 n₀}
    {L₁ : Link (𝓡 3) R3 n₁} {L₂ : Link (𝓡 3) R3 n₂} {L₃ : Link (𝓡 3) R3 n₃} {L₄ : Link (𝓡 3) R3 n₄}
    {L₅ : Link (𝓡 3) R3 n₅} (S : LinkCobordism L₀ L₁) (T : LinkCobordism L₁ L₂)
    (I : LinkCobordism L₂ L₃) (R : LinkCobordism L₃ L₄) (Q : LinkCobordism L₄ L₅) :
    (S.stack (T.stack (I.stack (R.stack Q)))).IsotopicB
      ((S.stack (T.stack (I.stack R))).stack Q) :=
  ((((LinkCobordism.isotopic_stack_assoc I R Q).symm.stack_right T).comp
    (LinkCobordism.isotopic_stack_assoc T _ Q).symm).stack_right S).comp
      (LinkCobordism.isotopic_stack_assoc S _ Q).symm

/-- **A cobordism from a twisted fused knot that is rationally onto**, to any knot with the diagram
`knotCode`.  It has genus `g` if there are `g` turns at the first two rings together. -/
theorem exists_isRationallyOnto_twisted {g : ℕ} {t : Fin 4 → ℤ} (ht : t 0 + t 1 = g)
    {J : Link (𝓡 3) R3 1} {D : Diagram.PlaneDiagram 1} {comp : knotPD.Dart → Fin 1}
    {par : knotPD.Dart → ℝ} (hm : knotPD.IsMarking knotCode.2 D comp par)
    (hJ : D.IsDiagramOf J) :
    ∃ W : LinkCobordism (twistedLink isTwistSites_ringSite disjoint_ringedKnot t) J,
      (∀ p : W.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) ∧
      eulerCharacteristic W.surface = -2 * g ∧ ∀ so
        (P : DiagramChoice (twistedLink isTwistSites_ringSite disjoint_ringedKnot t))
        (Q : DiagramChoice J), ∃ W' : LinkCobordism P.frame.link Q.frame.link,
          (P.track.stack W').IsotopicB (W.stack Q.track) ∧
            IsRationallyOnto so (X := ⟨P.diagram, P.frame, P.showsFrame⟩)
              (X' := ⟨Q.diagram, Q.frame, Q.showsFrame⟩) W' := by
  obtain ⟨A, B, C, hA, hpos, hB, hC, hχ, hY⟩ := exists_saddle_tube ht hm hJ
  obtain ⟨b, hb⟩ := exists_isRationallyOnto hA hB fun so => exists_tellsFromDots so hpos hB hC hχ
  obtain ⟨Y, V, u, h, S, R, hYb, hS, hR, hW⟩ := hY b
  obtain ⟨V', u', h', hav, I, hI, honto⟩ := hb Y hYb hR.exists_isotopy.choose.symm
  obtain ⟨hbot, hχW⟩ := hW u' h' hav I hI
  refine ⟨_, hbot, hχW, fun so P Q => ?_⟩
  have hP : P.track.IsTrack := ⟨_, P.isotopy, Link.Isotopy.isTrackOf_track _ _ _⟩
  have hQ : Q.track.IsTrack := ⟨_, Q.isotopy, Link.Isotopy.isTrackOf_track _ _ _⟩
  obtain ⟨_, _, hf⟩ := hP.reverse
  refine ⟨(P.track.reverse.stack S).stack (LinkCobordism.stack (L₁ := (B.beside Y u' h').link)
    (C.beside Y.link hav) (I.stack (R.stack Q.track))), ?_, honto u h
      (X := ⟨P.diagram, P.frame, P.showsFrame⟩) (Z := ⟨Q.diagram, Q.frame, Q.showsFrame⟩)
      (Fin.equiv_iff_eq.1 ⟨P.components⟩).symm
      (hasPosHessian_reverse_stack hf.hasPosHessian_reverse hS.hasPosHessian) ?_ (hR.stack hQ) so⟩
  · refine .comp ?_ (isotopicB_stack_assoc _ _ _ _ _)
    refine (LinkCobordism.isotopic_stack_assoc _ _ _).symm.comp (.stack_left ?_ _)
    exact ((LinkCobordism.isotopic_stack_assoc _ _ _).symm.comp
      (hP.isotopicB_stack_reverse.symm.stack_left S)).comp
        (LinkCobordism.isotopic_cylinder_stack S).symm
  · rw [eulerCharacteristic_reverse_surface, LinkCobordism.eulerCharacteristic_surface_stack,
      eulerCharacteristic_track hf, ← eulerCharacteristic_reverse_surface S, zero_add]
    exact hS.eulerCharacteristic_eq

end FurtherProofs.ExoticSurfaces

end
