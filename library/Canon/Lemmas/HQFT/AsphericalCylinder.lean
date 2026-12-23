/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Basic
import Canon.Lemmas.HomotopyFinite.ClassifyingSpaceMaps
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Topology.EilenbergMacLane

/-!
# Cylinders over an aspherical space

In an aspherical space a homotopy from a map on a closed manifold to itself that fixes the base
points is homotopic, with fixed ends, to the constant homotopy.  So the map of a cylinder over an
X-manifold is homotopic, relative to the boundary, to the map of the X-manifold after the
projection.

## Main results

* `FurtherTheory.GraphHQFT.exists_square_refl`: self-homotopies over a closed manifold.
* `FurtherTheory.GraphHQFT.homotopicRel_boundary_of_cylinder`: the maps of cylinders.
-/

open Set Topology HQFT HomotopyFinite
open scoped unitInterval Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {n : ℕ}

/-- **Self-homotopies that fix the base points are trivial**: in a space of type `K(G, 1)` such a
homotopy of a map on a closed manifold is homotopic, with fixed ends, to the constant homotopy. -/
theorem exists_square_refl (hX : IsEilenbergMacLaneOneB G X) (M : PointedClosedManifold n)
    {h : C(M.M, X)} (K : h.Homotopy h) (hK : ∀ p ∈ M.basepoints, ∀ t, K (t, p) = h p) :
    ∃ S : C(M.M × I × I, X), (∀ m t, S (m, 0, t) = K (t, m)) ∧ (∀ m t, S (m, 1, t) = h m) ∧
      ∀ m s, S (m, s, 0) = h m ∧ S (m, s, 1) = h m := by
  have := hX.1
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M.M
  obtain ⟨x₀⟩ := hX.1.nonempty
  obtain ⟨U, -, hsurj, hinj⟩ := exists_transport_of_mulEquiv x₀ (hX.2 x₀).1.some
  obtain ⟨N, C, hC, e, r, hr⟩ := exists_retract_gridComplex_euclidean M.M n
  refine exists_square_of_evalAt_eq hsurj hinj (fun x => (hX.2 x).2) hC e r hr K (.refl h)
    fun m => ?_
  have hrefl : ∀ m, U.toFun ((ContinuousMap.Homotopy.refl h).evalAt m) = 1 := fun m =>
    (U.toFun_congr _ (Path.refl (h m)) fun _ => rfl).trans (U.map_refl _)
  -- the track of a base point is constant, and the others are conjugate to it
  obtain ⟨p, ⟨hp, hpm⟩, -⟩ := M.existsUnique_basepoint m
  rw [← pathComponent_eq_connectedComponent] at hpm
  obtain ⟨γ⟩ := hpm
  have hγ := congrArg (fun τ : PathTransport M.M G => τ.toFun γ)
    (pullTransport_eq_gauge_of_homotopy U K)
  have hpK : U.toFun (K.evalAt p) = 1 :=
    (U.toFun_congr _ (Path.refl (h p)) fun t => hK p hp t).trans (U.map_refl _)
  simp only [PathTransport.gauge_toFun, hpK, mul_one] at hγ
  rw [hrefl]
  simpa using hγ

/-- **The maps of cylinders over an aspherical space**: the map of a cylinder over the X-manifold
`(M, g)` is homotopic, relative to the boundary, to the projection to `M` followed by `g`. -/
theorem homotopicRel_boundary_of_cylinder (hX : IsEilenbergMacLaneOneB G X) {x : X}
    {M : XManifold X x n} {W : XCobordism X x n} (C : M.Cylinder W) :
    W.charMap.HomotopicRel (M.charMap.comp ⟨fun w => (C.toDiffeomorph.symm w).1,
      continuous_fst.comp C.toDiffeomorph.symm.continuous⟩)
        ((𝓡∂ (n + 1)).boundary W.W) := by
  have hc := C.toDiffeomorph.continuous
  have hc' := C.toDiffeomorph.symm.continuous
  have h₀ : ∀ m, W.charMap (C.toDiffeomorph (m, 0)) = M.charMap m := fun m =>
    (congrArg W.charMap (C.zero m)).trans (C.base₀.charMap_comp m)
  have h₁ : ∀ m, W.charMap (C.toDiffeomorph (m, 1)) = M.charMap m := fun m =>
    (congrArg W.charMap (C.one m)).trans (C.base₁.charMap_comp m)
  let K : M.charMap.Homotopy M.charMap :=
    { toFun := fun p => W.charMap (C.toDiffeomorph (p.2, p.1))
      continuous_toFun := by fun_prop
      map_zero_left := h₀
      map_one_left := h₁ }
  obtain ⟨S, hS₀, hS₁, hS⟩ := exists_square_refl hX M.toPointedClosedManifold K fun p hp t =>
    (C.charMap_basepoint p hp t).trans (M.charMap_basepoint p hp).symm
  refine ⟨⟨⟨⟨fun q => S ((C.toDiffeomorph.symm q.2).1, q.1, (C.toDiffeomorph.symm q.2).2),
    by fun_prop⟩, fun w => ?_, fun w => hS₁ _ _⟩, fun s w hw => ?_⟩⟩
  · exact (hS₀ _ _).trans (congrArg W.charMap (C.toDiffeomorph.apply_symm_apply w))
  · rw [← W.range_union] at hw
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := hw
    · obtain ⟨m, rfl⟩ := C.base₀.toDiffeomorph.surjective m
      have h := (congrArg C.toDiffeomorph.symm (C.zero m).symm).trans
        (C.toDiffeomorph.symm_apply_apply _)
      exact (congrArg (fun q : M.M × I => S (q.1, s, q.2)) h).trans
        ((hS m s).1.trans (C.base₀.charMap_comp m).symm)
    · obtain ⟨m, rfl⟩ := C.base₁.toDiffeomorph.surjective m
      have h := (congrArg C.toDiffeomorph.symm (C.one m).symm).trans
        (C.toDiffeomorph.symm_apply_apply _)
      exact (congrArg (fun q : M.M × I => S (q.1, s, q.2)) h).trans
        ((hS m s).2.trans (C.base₁.charMap_comp m).symm)

end FurtherTheory.GraphHQFT

end
