import Canon.Bridge.Proofs.Heegaard.SmoothExistence
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists

/-!
# Diagrams of every large genus

A smooth Heegaard splitting can be stabilised as often as one likes, so a closed connected
oriented three-manifold has a diagram with analytic data of every large genus.  In particular the
three-sphere has one in every large genus, and a defect of absolute gradings vanishes on it; in
every large genus this is an end of a chain of systems.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.exists_forall_genus_diagram`: diagrams of
  every large genus. -/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

/-- A connected closed oriented three-manifold has flows with every large number of saddles. -/
theorem exists_forall_genus_flow (N : Canon.ClosedOrientedManifold 3) [ConnectedSpace N.carrier] :
    ∃ g₀ : ℕ, ∀ g, g₀ ≤ g → ∃ F : Canon.HeegaardFlow N, (F.zeros 1).card = g := by
  set o := Manifold.Orientation.ofOther N.orientation
  obtain ⟨g₀, H₁, H₂, h⟩ := Bridge.exists_isSmoothHeegaardSplitting o
  have hsplit : ∀ k, ∃ K₁ K₂ : Set N.carrier,
      Manifold3.IsSmoothHeegaardSplitting (g₀ + k) K₁ K₂ := by
    intro k
    induction k with
    | zero => exact ⟨H₁, H₂, h⟩
    | succ k ih =>
      obtain ⟨K₁, K₂, hK⟩ := ih
      obtain ⟨L₁, L₂, hs⟩ := Bridge.exists_isStabilisation hK
      exact ⟨L₁, L₂, Bridge.isSmoothHeegaardSplitting_of_isStabilisation o hK hs⟩
  refine ⟨g₀, fun g hg => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨K₁, K₂, hK⟩ := hsplit k
  obtain ⟨S, hS, -, -⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting hK
  exact ⟨S.flow, hS⟩

/-- **Diagrams of every large genus.** -/
theorem exists_forall_genus_diagram {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ g₀ : ℕ, ∀ g, g₀ ≤ g → ∃ D : AnalyticDiagram o, D.genus = g := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨g₀, hF⟩ := exists_forall_genus_flow N
  refine ⟨g₀, fun g hg => ?_⟩
  obtain ⟨F, hFg⟩ := hF g hg
  obtain ⟨g', X, _, _, _, _, _, _, oX, C, H₁, H₂, a, b, w, hg', h, -, hA⟩ :=
    Diag.exists_smoothDiagram_admissible_of_flow o Φ F
  obtain ⟨D, hDg, -⟩ := h.exists_analyticDiagram hA
  exact ⟨D, hDg.trans (hg'.trans hFg)⟩

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
