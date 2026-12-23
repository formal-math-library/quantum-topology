/-
Haken manifolds: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Manifold3.SufficientlyLarge.Proofs
import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall
import Canon.Other.Proofs.Lemmas.Manifold.HakenTransport
import Canon.Other.Proofs.Lemmas.Manifold.NotSufficientlyLarge

/-!
# Haken manifolds

`Canon.IsHaken`, the notion of the proofs, is stated for a topological space, and
`Manifold3.IsHaken`, the official one, for a manifold with half-space charts.  They differ in three
places: the first asks the manifold to be connected, it asks orientability of the topological
manifold, and its surface may have several components, each of which is no boundary parallel disc,
while the official surface is connected and no disc isotopic into the boundary.  On a connected
manifold the two notions agree.

## Main results

* `Published2.Links.Manifold3.isSufficientlyLarge_of_isHaken`: the surface.
* `Published2.Links.Manifold3.isHaken_iff`: the two notions of a Haken manifold.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Published2.Links.Manifold3

/-- The closed ball is not sufficiently large in the sense of the proofs. -/
theorem not_isSufficientlyLarge_closedBall :
    ¬ Canon.IsSufficientlyLarge (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
  exact Canon.not_isSufficientlyLarge_of_simplyConnected fun D _ h2 ⟨e⟩ =>
    Canon.isBoundaryParallel_of_disc e h2

/-- A Haken manifold of the proofs contains a surface that makes it sufficiently large in the
official sense. -/
theorem isSufficientlyLarge_of_isHaken {M : Type*} [TopologicalSpace M] (h : Canon.IsHaken M) :
    _root_.Manifold3.IsSufficientlyLarge M := by
  obtain ⟨_, _, hor, hirr, hsl⟩ := h
  have hMt : TopManifold.IsTopologicalManifold 3 M := .ofOther hor.1
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := hirr.exists_halfSpaceModel hor
  have := e.compactSpace
  have : ConnectedSpace X := e.surjective.connectedSpace e.continuous
  have hXor := hor.of_homeomorph e
  have hXirr := hirr.of_homeomorph e
  have hXsl := hsl.of_homeomorph e
  have := hXor.1.t2Space
  have hX : TopManifold.IsTopologicalManifold 3 X := .ofOther hXor.1
  suffices ∃ S : Set X, _root_.Manifold3.IsSufficientlyLarge.IsWitness S by
    obtain ⟨S, hS⟩ := this
    exact ⟨_, hS.image_of_isOpenEmbedding e.symm.isOpenEmbedding
      (by rw [e.symm.range_coe]; exact isClosed_univ) hMt⟩
  rcases (Canon.manifoldBoundary 3 X).eq_empty_or_nonempty with hb | hb
  · obtain ⟨-, S, ⟨x, hx⟩, hK, h2, hinc, -⟩ := hXsl
    have hSb : Canon.manifoldBoundary 2 S = ∅ :=
      image_eq_empty.1 (hinc.properlyEmbedded.boundary_eq.trans (by rw [hb, inter_empty]))
    exact ⟨_, _root_.Manifold3.isWitness_connectedComponentIn hX hK h2
      hinc.properlyEmbedded.isSurface hSb hinc.isPi1Injective hx (hinc.not_sphere x hx)
      (hinc.not_projectivePlane x hx)⟩
  · have hsphere := hXirr.isEmpty_boundaryComponent_homeomorph_sphere
      ⟨fun f => not_isSufficientlyLarge_closedBall (hXsl.of_homeomorph f)⟩
    by_cases hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 X)
    · exact _root_.Manifold3.exists_isWitness_of_pi1Injective_boundary hXor hb hsphere hinj
    · obtain ⟨φ, hφ, h2, R, hR, hRn⟩ := Canon.exists_disc_of_not_isPi1Injective_boundary hinj
      exact ⟨_, _root_.Manifold3.isWitness_range_of_disc hX hφ h2 R hR hRn⟩

/-- A manifold with half-space charts that is compact, connected, irreducible and orientable as a
topological manifold is orientable in its differentiable structure. -/
theorem isOrientableB_of_isHaken {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] (h : Canon.IsHaken M) :
    Manifold.IsOrientableB (𝓡∂ 3) M := by
  obtain ⟨_, _, hor, hirr, -⟩ := h
  obtain ⟨X, _, -, -, ⟨e⟩⟩ := hirr.exists_halfSpaceModel hor
  let _ : ChartedSpace (EuclideanHalfSpace 3) X := e.symm.chartedSpacePullback
  have : IsManifold (𝓡∂ 3) 1 X := e.symm.isManifold_pullback (𝓡∂ 3) 1
  have hX := hor.of_homeomorph e
  have := hX.1.t2Space
  have := (TopManifold.IsTopologicalManifold.ofOther hX.1).secondCountableTopology
  exact (Bridge.isOrientableB_halfSpace_of_isOrientableManifold hX).of_diffeomorph le_rfl
    (e.symm.diffeomorphPullback (𝓡∂ 3) 1)

/-- **The two notions of a Haken manifold agree**: a manifold `M` with half-space charts is Haken in
the sense of the proofs, `Canon.IsHaken M`, exactly when it is connected and a Haken manifold in the
official sense, `Manifold3.IsHaken M`. -/
theorem isHaken_iff {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] :
    Canon.IsHaken M ↔ ConnectedSpace M ∧ _root_.Manifold3.IsHaken M :=
  ⟨fun h => ⟨h.connectedSpace, h.compactSpace, isOrientableB_of_isHaken h,
    h.isIrreducible.toManifold3, isSufficientlyLarge_of_isHaken h⟩, fun ⟨_, h⟩ => h.toOther⟩

end Published2.Links.Manifold3
