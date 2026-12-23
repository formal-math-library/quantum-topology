/-
Closed oriented 3-manifolds up to homeomorphism and up to diffeomorphism.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.Manifold.GlueOpenPartition
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.DoubleComponents
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Closed oriented 3-manifolds up to homeomorphism and up to diffeomorphism

The proofs take closed oriented 3-manifolds up to orientation-preserving homeomorphism, the official
notions up to orientation-preserving diffeomorphism.  The two relations agree, for connected
manifolds and, one component at a time, for all.

## Main results

* `areOrientedHomeomorphic_iff`: the two relations agree.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Published2.Links.OrientedDiffeomorphism

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- Closed oriented 3-manifolds, connected or not, that are homeomorphic by an
orientation-preserving map are diffeomorphic by one. -/
theorem diffeomorphic_of_areOrientedHomeomorphic
    (h : Canon.AreOrientedHomeomorphic M.toOther.orientation N.toOther.orientation) :
    M.orientation.Diffeomorphic N.orientation := by
  obtain ⟨e, he⟩ := h
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  let V : ConnectedComponents M.carrier → Opens M.carrier := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩
  let W : ConnectedComponents M.carrier → Opens N.carrier := fun c =>
    ⟨e.symm ⁻¹' V c, (V c).isOpen.preimage e.symm.continuous⟩
  have key : ∀ c, ∃ Φ : V c ≃ₘ⟮𝓡 3, 𝓡 3⟯ W c,
      (M.orientation.restrictOpens (V c)).Preserves (N.orientation.restrictOpens (W c)) Φ := by
    intro c
    have hV : IsClosed (V c : Set M.carrier) :=
      (isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe
    have hW : IsClosed (W c : Set N.carrier) := hV.preimage e.symm.continuous
    have : CompactSpace (V c) := isCompact_iff_compactSpace.1 hV.isCompact
    have : CompactSpace (W c) := isCompact_iff_compactSpace.1 hW.isCompact
    let ε : V c ≃ₜ W c := e.sets (by ext; simp [W])
    have : ConnectedSpace (V c) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      have hx : (V x : Set M.carrier) = connectedComponent x :=
        connectedComponents_preimage_singleton
      exact isConnected_iff_connectedSpace.1 (hx ▸ isConnected_connectedComponent)
    have : ConnectedSpace (W c) := ε.surjective.connectedSpace ε.continuous
    have hε := he.restrict (V c) (W c) ε fun _ => rfl
    rw [← Manifold.Orientation.toOther_restrictOpens,
      ← Manifold.Orientation.toOther_restrictOpens] at hε
    obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ ε hε
    exact ⟨Φ, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hΦ⟩
  choose Φ hΦ using key
  obtain ⟨Ψ, hΨ, -⟩ := Manifold.exists_diffeomorph_of_open_partition M.orientation N.orientation
    V W (fun x => ⟨_, rfl, fun _ h => h.symm⟩) (fun x => ⟨_, rfl, fun _ h => h.symm⟩) Φ hΦ
  exact ⟨Ψ, hΨ⟩

/-- **Closed oriented 3-manifolds are homeomorphic by an orientation-preserving map exactly when
they are diffeomorphic by one.** -/
theorem areOrientedHomeomorphic_iff :
    Canon.AreOrientedHomeomorphic M.toOther.orientation N.toOther.orientation ↔
      M.orientation.Diffeomorphic N.orientation :=
  ⟨diffeomorphic_of_areOrientedHomeomorphic, fun ⟨f, hf⟩ => ⟨f.toHomeomorph,
    Canon.isTopologicallyOrientationPreserving_of_mdifferentiable (f.mdifferentiable (by simp))
      ((M.orientation.preserves_toOther_iff N.orientation f).2 hf)⟩⟩

end Published2.Links.OrientedDiffeomorphism
