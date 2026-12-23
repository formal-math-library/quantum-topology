/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.BodyChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.Orientation
import Canon.Lemmas.FurtherProofs.Exterior.CutCobordism
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Smooth models of topological submanifolds

A closed subset of a compact oriented 3-manifold that is a topological 3-manifold with boundary has
a smooth structure, by Moise's theorem.  With the orientation of the manifold around it is a
cobordism from its boundary to the empty surface.  Its inclusion need not be smooth, but local
cycles at inner points are the chains that it carries to local cycles.

## Main results

* `FurtherTheorems.GraphHQFT.exists_smoothModel`: the cobordism.
* `FurtherTheorems.GraphHQFT.exists_smoothModel_compl_interior`: the complement of the interior of a
  closed set.
* `FurtherTheorems.GraphHQFT.CutGraph.exists_smoothModel`: the exterior of a cut graph.
-/

open Set Function AlgebraicTopology TopManifold HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A compact oriented 3-manifold as a cobordism from its boundary to the empty surface. -/
def cobordismOfManifold {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    (o : ManifoldOrientation (𝓡∂ (2 + 1)) M) : HQFT.Cobordism.{0} 2 :=
  have h := HQFTExterior.exists_boundaryEnd o
    ((𝓡∂ (2 + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)) subset_rfl (by simp)
  { W := M
    orientation := o
    base₀ := h.choose
    base₁ := DefectTQFT.SphereCobordism.emptySurface
    incl₀ := h.choose_spec.choose
    incl₁ := isEmptyElim
    isClosedEmbedding₀ := h.choose_spec.choose_spec.1
    isClosedEmbedding₁ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
        rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
        exact isClosed_empty
    contMDiff₀ := h.choose_spec.choose_spec.2.1
    contMDiff₁ := fun m => isEmptyElim m
    disjoint_range := by simp [range_eq_empty]
    range_union := by
      rw [range_eq_empty (isEmptyElim : DefectTQFT.SphereCobordism.emptySurface.M → M), union_empty]
      exact h.choose_spec.choose_spec.2.2.1
    orientation₀ := h.choose_spec.choose_spec.2.2.2
    orientation₁ := fun m => isEmptyElim m }

/-- **Smooth models.**  A closed subset of a compact oriented 3-manifold that is a 3-manifold with
boundary is the image of a cobordism without outgoing end, with its orientation. -/
theorem exists_smoothModel {W : HQFT.Cobordism.{0} 2} {E : Set W.W} (hE : IsClosed E)
    (hm : IsTopologicalManifold 3 E)
    (hint : ∀ x : E, x ∉ boundary 3 E → (𝓡∂ (2 + 1)).IsInteriorPoint (x : W.W)) :
    ∃ (V : HQFT.Cobordism.{0} 2) (place : C(V.W, W.W)), IsEmpty V.base₁.M ∧ Injective place ∧
      range place = E ∧ place '' (𝓡∂ (2 + 1)).boundary V.W = Subtype.val '' boundary 3 E ∧
      ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → ∀ z : singularChain V.W 3,
        Manifold.IsLocalCycleAt V.orientation.toOrientation z w ↔
          Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 place z)
            (place w) := by
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE.isCompact
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hm
  let place : C(E, W.W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb : (𝓡∂ (2 + 1)).boundary E = boundary 3 E := boundary_eq_modelBoundary.symm
  obtain ⟨o, ho⟩ := exists_orientation_push (n := 3) W.orientation.toOrientation (f := place)
    Subtype.val_injective fun w hw => hint w fun h => by
      rw [← hb] at h
      exact disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hw h
  refine ⟨cobordismOfManifold (DefectTQFT.SphereCobordism.ofOrientation o), place,
    inferInstanceAs (IsEmpty DefectTQFT.SphereCobordism.emptySurface.M), Subtype.val_injective,
    Subtype.range_val, congrArg _ hb, fun w hw z => ?_⟩
  have := DefectTQFT.SphereCobordism.toOrientation_ofOrientation o
  exact this.symm ▸ ho w hw z

/-- **Smooth models of exteriors.**  The complement of the interior of a closed set has a smooth
model when it has half-space charts at the points of the set.  The boundary of the model is on the
set and on the boundary of the manifold. -/
theorem exists_smoothModel_compl_interior {W : HQFT.Cobordism.{0} 2} {A : Set W.W}
    (hA : IsClosed A)
    (h : ∀ x : ↥(interior A)ᶜ, (x : W.W) ∈ A → x ∈ boundary 3 ↥(interior A)ᶜ) :
    ∃ (V : HQFT.Cobordism.{0} 2) (place : C(V.W, W.W)), IsEmpty V.base₁.M ∧ Injective place ∧
      range place = (interior A)ᶜ ∧
      place '' (𝓡∂ (2 + 1)).boundary V.W =
        (interior A)ᶜ ∩ (A ∪ (𝓡∂ (2 + 1)).boundary W.W) ∧
      ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → ∀ z : singularChain V.W 3,
        Manifold.IsLocalCycleAt V.orientation.toOrientation z w ↔
          Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 place z)
            (place w) := by
  have hmem : ∀ {x : ↥(interior A)ᶜ}, x ∈ boundary 3 ↥(interior A)ᶜ ↔
      (x : W.W) ∈ A ∨ (x : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W := fun {x} => by
    rw [← boundary_eq_modelBoundary]
    exact mem_boundary_compl_interior hA h
  have hb : Subtype.val '' boundary 3 ↥(interior A)ᶜ =
      (interior A)ᶜ ∩ (A ∪ (𝓡∂ (2 + 1)).boundary W.W) := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hmem.1 hx⟩
    · exact fun hx => ⟨⟨x, hx.1⟩, hmem.2 hx.2, rfl⟩
  rw [← hb]
  refine exists_smoothModel isOpen_interior.isClosed_compl
    (isTopologicalManifold_compl_interior (isTopologicalManifold_cobordism W) hA h) fun x hx => ?_
  by_contra h
  exact hx (hmem.2 (Or.inr (((𝓡∂ (2 + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).2 h)))

/-- **The exterior of a cut graph has a smooth model.**  Its boundary consists of the frontier of
the body and the rest of the boundary of the manifold. -/
theorem CutGraph.exists_smoothModel {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W) :
    ∃ (V : HQFT.Cobordism.{0} 2) (place : C(V.W, W.W)), IsEmpty V.base₁.M ∧ Injective place ∧
      range place = Γ.exterior ∧
      place '' (𝓡∂ (2 + 1)).boundary V.W =
        Γ.exterior ∩ (Γ.body ∪ (𝓡∂ (2 + 1)).boundary W.W) ∧
      ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → ∀ z : singularChain V.W 3,
        Manifold.IsLocalCycleAt V.orientation.toOrientation z w ↔
          Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 place z)
            (place w) :=
  exists_smoothModel_compl_interior Γ.isCompact_body.isClosed Γ.mem_boundary_of_mem_body

end FurtherTheorems.GraphHQFT

end
