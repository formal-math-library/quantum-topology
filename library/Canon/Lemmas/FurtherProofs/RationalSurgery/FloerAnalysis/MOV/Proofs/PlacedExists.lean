/-
Bends of sides of a knot carry admissible diagrams.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedExists.Node
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMove
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.FlowMovable

/-!
# Admissible diagrams at bends

A bend of a side of a knot has positive genus, so the node that carries the knot and whose low
side is moved onto it has an admissible diagram, which follows the move.

## Main results

* `FloerAnalysis.MOV.genus_eq_of_isFlowMovable`.
* `FloerAnalysis.MOV.exists_isKnotPlaced_of_isBendOff`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open Canon

variable {M : ClosedOrientedManifold 3}

/-- Two nodes whose low sides are moved onto one set have the same genus. -/
theorem genus_eq_of_isFlowMovable {N N' : SplittingNode M} {V : Set M.carrier}
    (h : IsFlowMovable 3 N.middle.lowSide V) (h' : IsFlowMovable 3 N'.middle.lowSide V) :
    N.genus = N'.genus := by
  have key : ∀ {N₀ : SplittingNode M}, IsFlowMovable 3 N₀.middle.lowSide V →
      Canon.IsSurfaceOfType N₀.genus 0 (frontier V) := fun {N₀} h₀ => by
    obtain ⟨f, -, hf⟩ := SmallFacts.exists_diffeomorph_of_isFlowMovable h₀
    set m := N₀.middle
    have hι : Topology.IsEmbedding fun p => f (m.collar (p, 0)) :=
      f.toHomeomorph.isEmbedding.comp (Continuous.isClosedEmbedding
        (m.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
        fun _ _ e => congrArg Prod.fst (m.injective e)).isEmbedding
    have hr : range (fun p => f (m.collar (p, 0))) = frontier V := by
      rw [← hf, show (f '' m.lowSide) = f.toHomeomorph '' m.lowSide from rfl,
        ← f.toHomeomorph.image_frontier, m.closure_lowSide.1, prod_singleton, image_image,
        image_image, image_univ]
      rfl
    exact m.isSurfaceOfType.of_homeomorph
      (hι.toHomeomorph.trans (Homeomorph.setCongr hr))
  exact ((key h).unique (key h')).1

/-- A bend off a knot of a side of it, if it is a side, carries an admissible diagram. -/
theorem exists_isKnotPlaced_of_isBendOff [ConnectedSpace M.carrier] {K : Circle → M.carrier}
    (hK : Topology.IsEmbedding K) {U V : Set M.carrier} (hU : IsKnotSide K U)
    (hV : IsKnotSide K V) (hb : IsBendOff (range K) U V) :
    ∃ (Q : PointedDiagram) (y : Set Q.Surface) (e : Q.Surface → M.carrier),
      IsKnotPlaced Q y K V e ∧ Q.IsAdmissible := by
  obtain ⟨N₀, -, hN₀⟩ := hU
  obtain ⟨N, hc, hN⟩ := hV
  obtain ⟨N₁, hgenus, hN₁⟩ := hb.isBend.exists_node hN₀.isFlowMovable
  have hpos : 0 < N.genus := by
    rw [genus_eq_of_isFlowMovable hN.isFlowMovable hN₁.symm, hgenus]
    exact Nat.succ_pos _
  obtain ⟨Q, y, e, he, hQ⟩ := exists_isKnotPlaced_lowSide N hc hpos
  obtain ⟨e', he'⟩ := he.move hK hN
  exact ⟨Q, y, e', he', hQ⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
