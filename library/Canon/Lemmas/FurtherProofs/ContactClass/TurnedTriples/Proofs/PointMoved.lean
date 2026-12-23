/-
A point of the surface of a placed triple is moved to any other one along the side.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.MovedSides
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Basic
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.Slides

/-!
# Moves of a point along a side

The surface of a triple placed at a side is connected and is away from the tube of the dual knot.
So one of its points is moved to any other one by an isotopy that fixes the tube and ends at a
diffeomorphism which keeps the side.

## Main result

* `FurtherProofs.ContactClass.IsTurnedTriple.exists_pointMove`
-/

open Set HeegaardFloer FloerAnalysis Canon Bridge.Stable
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}

/-- **A point of the surface is moved to any other one** by an isotopy that fixes the tube of the
dual knot and ends at a diffeomorphism which keeps the side. -/
theorem IsTurnedTriple.exists_pointMove (h : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U) (x y : D.Surface) :
    ∃ H : ℝ → X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × X₀.carrier => H a.1 a.2) ∧
      (∀ y, H 0 y = y) ∧ (∀ t, ∀ y ∈ E.tube.closedTube, H t y = y) ∧ H 1 '' U = U ∧
      H 1 (e x) = e y := by
  obtain ⟨N, hN⟩ := hU
  have hflat : IsFlatSide (M := X₀.carrier) U := (isFlatSide_lowSide N).of_isFlowMovable hN
  have hdis : Disjoint (frontier U) E.tube.closedTube :=
    (h.disjoint.mono_right frontier_subset_closure).symm
  have hmem (z : D.Surface) : e z ∈ frontier U \ E.tube.closedTube :=
    have hz : e z ∈ frontier U := h.placed.range_eq ▸ mem_range_self z
    ⟨hz, disjoint_left.1 hdis hz⟩
  let X₁ : BasedThreeManifold := { X₀ with basepoint := E.knot 0 1 }
  obtain ⟨_, ⟨Ψ, hΨ, h0, rfl, hk⟩, hd⟩ := FloerNaturality.exists_isSlide_apply_eq (X := X₁)
    E.tube.isClosed_closedTube (range_core_subset_closedTube E.tube (mem_range_self 1)) hflat
    (hdis.inter_eq ▸ finite_empty) (hmem x) (hmem y)
  exact ⟨fun t => (Ψ t).toDiffeomorph, hΨ, h0, fun t y hy => ((hk t).2 y hy).self_of_nhds,
    (hk 1).1, hd⟩

end FurtherProofs.ContactClass

end
