/-
Diagrams of every large genus, and those of the three-sphere as ends of chains.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.DegreeAgreement
import Canon.Lemmas.FloerTheory.GradingDefect.Defect
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.HeegaardFloer.Proofs.SphereValue

/-!
# Diagrams of every large genus

A smooth Heegaard splitting can be stabilised as often as one likes, so a closed connected
oriented three-manifold has a diagram with analytic data of every large genus.  In particular the
three-sphere has one in every large genus, and a defect of absolute gradings vanishes on it; in
every large genus this is an end of a chain of systems.

## Main results

* `FloerTheory.GradingAgreement.exists_forall_genus_diagram`: diagrams of every large genus.
* `FloerTheory.GradingAgreement.exists_forall_genus_agree_sphere`: agreement there.
* `FloerTheory.GradingAgreement.exists_forall_genus_eq_zero_sphere`: the end at the three-sphere
  in every large genus.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.GradingAgreement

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

/-- **The end at the three-sphere.**  In every large genus some diagram of the three-sphere has a
given defect vanish on it. -/
theorem exists_forall_genus_eq_zero_sphere {f : DegreeFamily} (hf : GradingDefect.IsDefect f)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ g₀ : ℕ, ∀ g, g₀ ≤ g → ∃ D : AnalyticDiagram o, D.genus = g ∧ 0 < D.genus ∧
      ∀ t, ∀ x ∈ D.spinGenerators t, f D x = 0 := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  obtain ⟨g₀, h⟩ := exists_forall_genus_diagram o
  refine ⟨g₀ + 1, fun g hg => ?_⟩
  obtain ⟨D, rfl⟩ := h g (by omega)
  exact ⟨D, rfl, by omega, fun t => hf.sphere D t (by omega)⟩

/-- In every large genus some diagram of the three-sphere has two absolute gradings agree on
it. -/
theorem exists_forall_genus_agree_sphere {deg deg' : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (hdeg' : IsAbsoluteGrading deg')
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ g₀ : ℕ, ∀ g, g₀ ≤ g → ∃ D : AnalyticDiagram o, D.genus = g ∧ 0 < D.genus ∧
      ∀ t, ∀ x ∈ D.spinGenerators t, deg D x = deg' D x := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  obtain ⟨g₀, h⟩ := exists_forall_genus_diagram o
  refine ⟨g₀ + 1, fun g hg => ?_⟩
  obtain ⟨D, rfl⟩ := h g (by omega)
  exact ⟨D, rfl, by omega, fun t => CorrectionTerm.agree_of_sphere hdeg hdeg' D (by omega) t⟩

end FloerTheory.GradingAgreement

end
