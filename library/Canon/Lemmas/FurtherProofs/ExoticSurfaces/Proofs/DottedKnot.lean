/-
The surface under a positive diagram of a knot tells a cycle from its dots.
-/
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.PositiveCycle
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.SaddleOnto
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ForcedValue

/-!
# Positive knots and dots

A surface without births from a positive diagram of a knot to the empty link, with the Euler
characteristic of Seifert's algorithm, tells a cycle in degree zero from its dots.

## Main result

* `FurtherProofs.ExoticSurfaces.exists_tellsFromDots`.
-/

noncomputable section

open BarNatan Lasagna
open scoped Manifold
open Canon.LinkHomology (formalChains pointDot)
open TopologicalFour.BallSurfaces

namespace FurtherProofs.ExoticSurfaces

/-- **A surface under a positive diagram tells a cycle from its dots**, if it has no births and the
Euler characteristic of Seifert's algorithm. -/
theorem exists_tellsFromDots
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {A B : DrawnRecord} (hA : ∀ c, A.diagram.toCode.1.sign A.diagram.toCode.2 c = 1)
    (hB : B.frame.n = 0) {C : Knot.LinkCobordism A.link B.link} (hC : C.reverse.HasPosHessian)
    (hχ : AlgebraicTopology.eulerCharacteristic C.surface =
      A.diagram.toCode.1.numCircles (fun _ => false) - A.diagram.toCode.1.numCrossings) :
    ∃ a, TellsFromDots so C a := by
  have hn := DrawnRecord.numCrossings_eq_zero hB
  obtain ⟨φ, hφ, hne⟩ := HaydenSundberg.exists_colourPairing_ne_zero C hC
  obtain ⟨v, hv, hd, h0, hp⟩ := exists_cycle_of_isPositive hA hn hB C hχ hφ hne
  obtain ⟨a, rfl⟩ := exists_recordChains_eq (so := so) (X := A) hv
  have ha : (A.diagram.chainsOver ℤ (so A.diagram)).d 0 (0 + 1) a = 0 := by
    refine recordChains_injective (0 + 1) ?_
    rw [map_zero, ← khovanovDifferential_recordChains]
    exact hd
  refine ⟨a, ha, ⟨φ, hφ, ?_⟩, fun {p a' c} ha' hc h => hp p ?_⟩
  · rw [map_zero, h0]
    exact .refl _
  · have hE : IsEmpty (Fin B.frame.drawnDiagram.diagram.numCrossings) := by
      rw [show B.frame.drawnDiagram.diagram.numCrossings = 0 from hn]
      infer_instance
    subst h
    obtain ⟨ε, w, hw⟩ := hc.agreeUpToSign (d_eq_zero_of_pointDot ha ha') hφ
    rw [map_zero, zero_sub, khovanovDifferential_eq_zero, LinearMap.zero_apply, zero_eq_neg] at hw
    rw [← ha']
    exact (smul_eq_zero.1 hw).resolve_left ε.ne_zero

end FurtherProofs.ExoticSurfaces

end
