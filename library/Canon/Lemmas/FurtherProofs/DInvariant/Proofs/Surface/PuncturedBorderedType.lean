import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.SmallCompact
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Punctured bordered surfaces without boundary are of finite type

A punctured bordered surface (`FurtherProofs.DInvariant.Surface.IsPuncturedBordered`) is a compact
oriented surface `K` minus a finite set `P` of points which meets every boundary component of `K`.
If the punctured surface has no boundary, then `K` has none: its boundary would lie in `P`, and a
non-empty boundary is infinite. So `K` is a closed oriented surface, each of its finitely many
components is a closed surface of some genus, by the classification of the two-dimensional bordisms
(`BordismB.isTyped`), and the punctured surface is of finite type
(`FurtherProofs.DInvariant.Surface.IsFiniteType`): each of its components is a component of `K`
minus the points of `P` in it.

## Main results

* `FurtherProofs.DInvariant.Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty`:
  every component of a compact Hausdorff oriented smooth surface without boundary is a closed
  surface of some genus. -/

open Set Topology Metric

open scoped Manifold ContDiff

universe u

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

section Closed

variable {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]

/-- **The components of a closed oriented surface.**  Every connected component of a compact
Hausdorff oriented smooth surface without boundary, charted over the half-plane, is a closed
surface of some genus: the surface is a two-dimensional bordism between empty manifolds, and the
components of a bordism have a type (`BordismB.isTyped`). -/
theorem exists_isOfType_connectedComponent_of_boundary_eq_empty
    (oK : Manifold.Orientation (𝓡∂ 2) K) (hK : (𝓡∂ 2).boundary K = ∅) (y : K) :
    ∃ g : ℕ, IsOfType ↥(connectedComponent y) g 0 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : Small.{0} K := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 2) K
  let ψ : Shrink.{0} K ≃ₜ K := (Shrink.homeomorph K).symm
  let _ : ChartedSpace (EuclideanHalfSpace 2) (Shrink.{0} K) := ψ.chartedSpacePullback
  have : IsManifold (𝓡∂ 2) ∞ (Shrink.{0} K) := ψ.isManifold_pullback (𝓡∂ 2) ∞
  let d : Shrink.{0} K ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K := ψ.diffeomorphPullback (𝓡∂ 2) ∞
  let o₀ : Manifold.Orientation (𝓡∂ 2) (Shrink.{0} K) :=
    oK.comap d (d.contMDiff.of_le (mod_cast le_top))
      fun x => (d.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have : CompactSpace (Shrink.{0} K) := ψ.symm.compactSpace
  have : T2Space (Shrink.{0} K) := ψ.symm.t2Space
  have : BoundarylessManifold (𝓡∂ 2) K := ModelWithCorners.Boundaryless.of_boundary_eq_empty hK
  have : BoundarylessManifold (𝓡∂ 2) (Shrink.{0} K) := d.symm.boundarylessManifold hn
  let W : BordismB (BordismB.ClosedOrientedManifold.empty 1)
      (BordismB.ClosedOrientedManifold.empty 1) := BordismB.ofClosed (Shrink.{0} K) o₀
  have hE : IsEmpty (ConnectedComponents (BordismB.ClosedOrientedManifold.empty 1).carrier) :=
    ⟨fun c => by
      obtain ⟨z, -⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim z⟩
  let c : ConnectedComponents W.carrier := ConnectedComponents.mk (ψ.symm y)
  have hcount : BordismB.endCount W c = 0 := by
    rw [BordismB.endCount]
    exact Nat.card_of_isEmpty
  have h := BordismB.isTyped W c
  rw [hcount] at h
  have hfib : (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) = connectedComponent (ψ.symm y) :=
    connectedComponents_preimage_singleton
  have himg : ψ '' connectedComponent (ψ.symm y) = connectedComponent y := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · have h1 := ψ.continuous.image_connectedComponent_subset (ψ.symm y)
      rwa [ψ.apply_symm_apply] at h1
    · exact ⟨ψ.symm z, ψ.symm.continuous.image_connectedComponent_subset y
        (mem_image_of_mem _ hz), ψ.apply_symm_apply z⟩
  exact ⟨_, h.of_homeomorph ((Homeomorph.setCongr hfib).trans
    ((ψ.image _).trans (Homeomorph.setCongr himg)))⟩

end Closed

end FurtherProofs.DInvariant.Surface
