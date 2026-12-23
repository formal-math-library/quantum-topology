/-
Bordisms to nothing represented by one diagram are diffeomorphic.
-/
import Canon.Bordism.Relabel
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.IsotopyTransfer
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandleEnds
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.IsotopyFamily
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.PieceHomeomorph
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.StartOrientation

/-!
# Bordisms with one diagram

Two bordisms to nothing with parametrised starts which are represented by one diagram are
diffeomorphic, the diffeomorphism preserving orientation and agreeing with the collars near the
starts through a diffeomorphism of these; on the start it carries the one parametrisation to one
isotopic to the other.

Route: the homeomorphism over the parametrisations given by the splittings is moved on the
boundary to a diffeomorphism of the starts and smoothed relative to the collars.

## Main results

* `FloerTheory.BorderedSides.exists_diffeomorph_of_represents`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter BorderedFloer BordismPresentation

noncomputable section

namespace FloerTheory.BorderedSides

/-- **The diffeomorphism.** -/
theorem exists_diffeomorph_of_represents {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} {M₀ N₀ M N : BordismB.ClosedOrientedManifold 2}
    {W₀ : BordismB M₀ N₀} {W : BordismB M N} [IsEmpty N₀.carrier] [IsEmpty N.carrier]
    {ψ₀ : Z.Surface ≃ₜ M₀.carrier} {φ : Z.Surface → W.carrier}
    (h₀ : H.Represents W₀.orientation fun x => W₀.inCollar (Manifold.halfLineMk 0, ψ₀ x))
    (h : H.Represents W.orientation φ) :
    ∃ (q : M₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
      (Φ : W₀.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.carrier) (ε : ℝ),
      0 < ε ∧ W₀.orientation.Preserves W.orientation Φ ∧
      (∀ p : EuclideanHalfSpace 1 × M₀.carrier, p.1.1 0 < ε →
        Φ (W₀.inCollar p) = W.inCollar (p.1, q p.2)) ∧
      ∃ K : C(I × Z.Surface, W.carrier),
        (∀ z, K (0, z) = Φ (W₀.inCollar (Manifold.halfLineMk 0, ψ₀ z))) ∧
        (∀ z, K (1, z) = φ z) ∧ range K ⊆ (𝓡∂ 3).boundary W.carrier := by
  have := h.1.compactSpace
  have := h.1.connectedSpace
  have := h₀.1.connectedSpace
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
    ((convex_closedBall _ _).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have : ConnectedSpace M₀.carrier :=
    (ψ₀.surjective.comp (Quot.mk_surjective (r := Z.IsGlued))).connectedSpace
      (ψ₀.continuous.comp continuous_quot_mk)
  obtain ⟨-, -, -, -, -, -, -, -, F, -, -, hF, -, -, -⟩ :=
    exists_homeomorph_of_represents isDiagramHomeomorph_refl h₀ h
  obtain ⟨β, hβ⟩ := W.exists_homeomorph_boundary
  set ψ : Z.Surface ≃ₜ M.carrier := (h.1.isEmbedding_boundary.1.toHomeomorph.trans
    (Homeomorph.setCongr h.1.isEmbedding_boundary.2)).trans β.symm
  have hψ : ∀ x, W.inCollar (Manifold.halfLineMk 0, ψ x) = φ x := fun x => by
    rw [← hβ]
    simp only [ψ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl
  set θ : M₀.carrier ≃ₜ M.carrier := ψ₀.symm.trans ψ with hθ
  obtain ⟨q, hq⟩ := Canon.exists_diffeomorph_areIsotopic θ
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := exists_family_of_areIsotopic hq
  set G : I → M.carrier ≃ₜ M.carrier := fun t => θ.symm.trans (Q t)
  have hG : Continuous fun p : I × M.carrier => G p.1 p.2 :=
    hQ.comp (continuous_fst.prodMk (θ.symm.continuous.comp continuous_snd))
  have hG0 : ∀ x, G 0 x = x := fun x => by simp [G, hQ0]
  have hG1 : ∀ z, G 1 (ψ z) = q (ψ₀ z) := fun z => by
    simp [G, hQ1, hθ]
  -- the diffeomorphism of the starts keeps orientation
  have hor : PreservesBoundaryOrientation Z W.orientation
      fun x => W.inCollar (Manifold.halfLineMk 0, q (ψ₀ x)) := by
    have h1 := (preservesBoundaryOrientation_isotopy_iff (W := W) ψ G hG 0 1).1
      (by simpa only [hG0, hψ] using h.1.orientation)
    simpa only [hG1] using h1
  have hqp := preserves_of_preservesBoundaryOrientation ψ₀ q h₀.1.orientation hor
  -- the homeomorphism is moved on the boundary
  obtain ⟨Φ₁, hΦ₁, -, -⟩ := exists_homeomorph_of_boundary_isotopy_regular W.orientation
    (fun t => β.symm.trans ((G t).trans β))
    (β.continuous.comp (hG.comp (continuous_fst.prodMk (β.symm.continuous.comp continuous_snd))))
    (fun y => by simp [hG0])
  set T := W.relabelIn q hqp
  have hin : ∀ x, (F.trans Φ₁) (W₀.inEnd x) = T.inEnd x := fun x => by
    show Φ₁ (F (W₀.inCollar (Manifold.halfLineMk 0, x))) =
      W.inCollar (Manifold.halfLineMk 0, q x)
    have hx := hF (ψ₀.symm x)
    rw [ψ₀.apply_symm_apply] at hx
    rw [hx, ← hψ, ← hβ, ← hΦ₁, ← hβ]
    simp [hG1]
  obtain ⟨b, Φ, ψ₁, ε, hε, -, hi, -⟩ :=
    Handle.exists_diffeomorph_of_homeomorph (W := W₀) (W' := T) (F.trans Φ₁) hin isClosed_empty
      fun w hw => hw.elim
  have hΦ : ∀ p : EuclideanHalfSpace 1 × M₀.carrier, p.1.1 0 < ε →
      Φ (W₀.inCollar p) = W.inCollar (p.1, q p.2) := fun p hp => (hi p hp).1
  have hz : ∀ z, Φ (W₀.inCollar (Manifold.halfLineMk 0, ψ₀ z)) =
      W.inCollar (Manifold.halfLineMk 0, q (ψ₀ z)) := fun z =>
    hΦ _ (show (Manifold.halfLineMk 0).1 0 < ε by simpa [Manifold.halfLineMk] using hε)
  refine ⟨q, Φ, ε, hε, fun w => ?_, hΦ, ⟨fun p => W.inCollar
    (Manifold.halfLineMk 0, G (unitInterval.symm p.1) (ψ p.2)),
    W.continuous_inCollar.comp (continuous_const.prodMk (hG.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (ψ.continuous.comp continuous_snd))))⟩, fun z => ?_, fun z => ?_, ?_⟩
  · obtain ⟨x⟩ : Nonempty M₀.carrier := inferInstance
    exact Handle.preservesAt_of_inEnd_mem_connectedComponent hε (fun p hp => (hi p hp).1)
      (x := x) (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _)
  · refine Eq.trans ?_ (hz z).symm
    simp [hG1]
  · simp [hG0, hψ]
  · rintro _ ⟨p, rfl⟩
    show W.inCollar (Manifold.halfLineMk 0, _) ∈ _
    rw [← hβ]
    exact (β _).2

end FloerTheory.BorderedSides

end
