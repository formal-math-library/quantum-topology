/-
Stabilisation chains from chains of bends.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.Stable.Isotopy
import Canon.Lemmas.Manifold3.StabilisationImage

/-!
# Stabilisation chains

A chain of bends from the low side of a node gives a chain of stabilisations of every surface
ambient isotopic to the middle surface, each a Heegaard surface of the genus one more than that
before, ending in a surface ambient isotopic to the frontier of the last set. With the confluence
of bends this gives common stabilisations, up to ambient isotopy, of any two middle surfaces.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Bridge.Stable

open _root_.Bridge _root_.Bridge.Stable
open Canon Manifold3

variable {M : ClosedOrientedManifold 3}

/-- A set moved to the low side of a node has a frontier which is a Heegaard surface of the
genus of the node, and its closure and complement are such a splitting. -/
theorem isSmoothHeegaardSplitting_of_isFlowMovable {N : SplittingNode M} {U : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) :
    IsSmoothHeegaardSplitting N.genus (closure U) Uᶜ ∧ closure U ∩ Uᶜ = frontier U := by
  obtain ⟨e, -, he, hec, hef⟩ := exists_isIsotopyEnd_of_isFlowMovable hU
  have h := (isSmoothHeegaardSplitting_node N).image e
  have hcompl : e '' N.middle.lowSideᶜ = Uᶜ :=
    (e.toHomeomorph.image_compl _).trans (congrArg compl he)
  rw [hec, hcompl] at h
  refine ⟨h, ?_⟩
  rw [← hec, ← hcompl, ← hef, ← image_inter (f := ⇑e) e.injective,
    closure_lowSide_inter_compl]

end FurtherProofs.RationalSurgery.Bridge.Stable

end
