/-
Orientations of two split manifolds with the same surface and sides.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesFlow
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Orientation

/-!
# Orientations of two nodes with the same surface

Two split manifolds are carried by homeomorphisms to a third manifold, so that the same oriented
surface and the same two sides come out.  If the first homeomorphism keeps orientation, then the
collar of the first manifold shows that the second one does so as well.

## Main results

* `Published3.Links.CodeDiagram.areOrientedHomeomorphic_of_node`.
-/

open Set Function Topology Canon
open scoped Manifold ContDiff

namespace Published3.Links.CodeDiagram

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {M M₀ M' : ClosedOrientedManifold 3} {F : ClosedOrientedManifold 2}

/-- The collar of a node, read in another manifold, is an open embedding. -/
theorem isOpenEmbedding_collar {N : SplittingNode M₀}
    (φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier) (Ψ : M₀.carrier ≃ₜ M.carrier) :
    IsOpenEmbedding fun z : F.carrier × ℝ => Ψ (N.middle.collar (φ z.1, z.2)) := by
  have h : IsOpenEmbedding N.middle.collar :=
    .of_continuous_injective_isOpenMap N.middle.isLocalDiffeomorph.contMDiff.continuous
      N.middle.injective N.middle.isLocalDiffeomorph.isOpenMap
  exact Ψ.isOpenEmbedding.comp (h.comp
    (φ.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)

/-- If one homeomorphism from the manifold of a node keeps orientation, then so does every other
which puts the same oriented surface and the same sides into the target. -/
theorem areOrientedHomeomorphic_of_node [ConnectedSpace M.carrier] [Nonempty F.carrier]
    {N : SplittingNode M₀} {N' : SplittingNode M'}
    {φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier}
    {φ' : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N'.middle.surface.carrier} {Ψ : M₀.carrier ≃ₜ M.carrier}
    {Ψ' : M'.carrier ≃ₜ M.carrier} {incl : F.carrier → M.carrier} {U V : Set M.carrier}
    (hφ : IsOrientationPreserving F.orientation N.middle.surface.orientation φ)
    (hφ' : IsOrientationPreserving F.orientation N'.middle.surface.orientation φ')
    (hι : ∀ q, Ψ (N.middle.collar (φ q, 0)) = incl q)
    (hι' : ∀ q, Ψ' (N'.middle.collar (φ' q, 0)) = incl q) (hU : Ψ '' closure N.middle.lowSide = U)
    (hU' : Ψ' '' closure N'.middle.lowSide = U) (hV : Ψ '' N.middle.lowSideᶜ = V)
    (hV' : Ψ' '' N'.middle.lowSideᶜ = V)
    (hΨ : IsTopologicallyOrientationPreserving M₀.orientation M.orientation Ψ) :
    AreOrientedHomeomorphic M'.orientation M.orientation := by
  obtain ⟨p⟩ := ‹Nonempty F.carrier›
  obtain ⟨c, hp, hcp, hcs, hcs', hco⟩ := exists_positiveChartAt F.orientation p
  refine SplittingNode.areOrientedHomeomorphic_of_collar hφ' hι' hU' hV' hp hcp hcs
    (hcs'.mdifferentiableAt (by simp)) hco (isOpenEmbedding_collar φ Ψ) hι (fun q t h => ?_)
    (fun q t h => ?_) ?_
  · rw [← hU, Ψ.injective.mem_set_image] at h
    exact (N.middle.collar_mem_closure_lowSide_iff _ t).1 h
  · rw [← hV, Ψ.injective.mem_set_image] at h
    exact not_lt.1 (mt (N.middle.isSideCollar.mem_iff (φ q) t).2 h)
  · have h0t : (0 : E2) ∈ c.target := hcp ▸ c.map_source hp
    have hcp' : c.symm 0 = p := by rw [← hcp, c.left_inv hp]
    have hd := hcs'.mdifferentiableAt (by simp)
    have hgo : PreservesOrientation (differential (𝓡 2) (𝓡 2) (φ ∘ c.symm) 0).toLinearMap
        (euclideanOrientation 2) (N.middle.surface.orientation.orient ((φ ∘ c.symm) 0)) := by
      rw [differential_comp (φ.mdifferentiable (by simp) _) hd]
      exact (preservesOrientation_differential_symm hp hcp hcs hd hco).comp
        (hcp' ▸ hφ (c.symm 0))
    have hgi : InjOn (φ ∘ c.symm) c.target := φ.injective.comp_injOn c.symm.injOn
    have hgc : ContinuousOn (φ ∘ c.symm) c.target :=
      φ.continuous.comp_continuousOn c.continuousOn_symm
    have hK := isTopologicallyOrientationPreservingAt_collarRead (g := φ ∘ c.symm)
      (fun q => N.middle.isLocalDiffeomorph.mdifferentiable (by simp) q) N.middle.injective
      c.open_target h0t hgc hgi ((φ.mdifferentiable (by simp) _).comp 0 hd) hgo
      (N.middle.preservesOrientation _)
    refine (isTopologicallyOrientationPreservingAt_comp_iff
      (c.open_target.preimage (by fun_prop : Continuous fun v => (planeLineSplit v).1))
      (by simpa using h0t) ?_ ?_ isOpen_univ (mem_univ _) Ψ.continuous.continuousOn
      Ψ.injective.injOn hK).2 ((isTopologicallyOrientationPreserving_iff_forall_at.1 hΨ).2 _)
    · exact N.middle.isLocalDiffeomorph.contMDiff.continuous.comp_continuousOn
        ((hgc.comp (by fun_prop : Continuous fun v => (planeLineSplit v).1).continuousOn
          fun v hv => hv).prodMk (by fun_prop))
    · intro v hv w hw e
      have he := Prod.ext_iff.1 (N.middle.injective e)
      exact planeLineSplit.injective (Prod.ext (hgi hv hw he.1) he.2)

end Published3.Links.CodeDiagram
