/-
Compact topological surfaces with orientable interior have types.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.LowDimension
import Canon.Lemmas.Knot.SpanBordismLink
import Canon.Lemmas.Manifold3.TwoSidedOrientation
import Canon.Surface.ConjugacyProblem.Proofs.Double.SmoothModel
import Canon.Surface.ConjugacyProblem.Proofs.Double.Surface

/-!
# Compact topological surfaces

A compact connected topological surface with orientable interior is of some type `(g, n)`.  Its
boundary is a finite disjoint union of circles, and its double is a closed orientable surface, in
which these circles become smooth after a homeomorphism, so that the surface is homeomorphic to a
smooth one.  The interior is orientable when the product of the surface with the line maps
injectively into an oriented 3-manifold, as it does for the fibre of a bundle over the circle.

## Main results

* `FurtherTheorems.AlexanderNorm.exists_circles_boundary`: the boundary circles.
* `FurtherTheorems.AlexanderNorm.exists_isOfType_of_rOrientation_compl_boundary`: the type.
* `FurtherTheorems.AlexanderNorm.exists_isOfType_of_injective_prod_real`: surfaces in 3-manifolds.
-/

open Set Topology Function

namespace FurtherTheorems.AlexanderNorm

variable {F : Type} [TopologicalSpace F] [CompactSpace F]

/-- **The boundary of a compact surface** is a finite disjoint union of circles. -/
theorem exists_circles_boundary (hF : TopManifold.IsTopologicalManifold 2 F) :
    ∃ (k : ℕ) (c : Fin k → C(Circle, F)), (∀ i, Injective (c i)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      ⋃ i, range (c i) = TopManifold.boundary 2 F := by
  have hY := hF.isTopologicalManifold_boundary (n := 1)
  have := hY.t2Space
  have := hY.secondCountableTopology
  have : CompactSpace ↥(TopManifold.boundary 2 F) := isCompact_iff_compactSpace.1
    (TopManifold.isClosed_boundary_of_forall_exists_chart hF.exists_halfSpace_chart).isCompact
  choose e he using TopManifold.exists_chart_boundary (n := 1) (X := F)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ↥(TopManifold.boundary 2 F) :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) ↥(TopManifold.boundary 2 F)
  -- each component is a circle, since it is compact
  have φ : ∀ c : ConnectedComponents ↥(TopManifold.boundary 2 F),
      Circle ≃ₜ ((↑) ⁻¹' {c} : Set ↥(TopManifold.boundary 2 F)) := fun c => Nonempty.some <| by
    have : CompactSpace ((↑) ⁻¹' {c} : Set ↥(TopManifold.boundary 2 F)) :=
      isCompact_iff_compactSpace.1
        (isClosed_singleton.preimage ConnectedComponents.continuous_coe).isCompact
    obtain ⟨-, ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩⟩ := FurtherTheory.GluedManifold.isOpen_component_and_line_or_circle
      (M := ↥(TopManifold.boundary 2 F)) ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩ c
    · exact absurd φ.compactSpace (not_compactSpace_iff.2 inferInstance)
    · exact ⟨φ.symm⟩
  have : Finite (ConnectedComponents ↥(TopManifold.boundary 2 F)) := finite_of_compact_of_discrete
  obtain ⟨k, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents ↥(TopManifold.boundary 2 F))
  refine ⟨k, fun i => ⟨fun z => (φ (σ.symm i) z).1.1, by fun_prop⟩, fun i z w h =>
    (φ _).injective (Subtype.ext (Subtype.ext h)), fun i j hij => disjoint_left.2 ?_,
    Subset.antisymm (iUnion_subset fun i => ?_) fun x hx => ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨w, h⟩
    refine hij (σ.symm.injective ?_)
    rw [← (φ (σ.symm i) z).2, ← (φ (σ.symm j) w).2]
    exact congrArg _ (Subtype.ext h.symm)
  · rintro _ ⟨z, rfl⟩
    exact (φ (σ.symm i) z).1.2
  · obtain ⟨i, hi⟩ := σ.symm.surjective ↑(⟨x, hx⟩ : ↥(TopManifold.boundary 2 F))
    exact mem_iUnion.2 ⟨i, (φ (σ.symm i)).symm ⟨⟨x, hx⟩, hi.symm⟩, by simp⟩

/-- **Compact surfaces have types.**  A compact connected topological surface with orientable
interior is of some type `(g, n)`. -/
theorem exists_isOfType_of_rOrientation_compl_boundary [ConnectedSpace F]
    (hF : TopManifold.IsTopologicalManifold 2 F)
    (μ : TopManifold.ROrientation ℤ 2 ↥(TopManifold.boundary 2 F)ᶜ) :
    ∃ g n, Surface.IsOfType F g n 0 := by
  have := hF.t2Space
  rcases (TopManifold.boundary 2 F).eq_empty_or_nonempty with hb | ⟨b, hb⟩
  · obtain ⟨ρ⟩ : Nonempty (TopManifold.ROrientation ℤ 2 F) := by
      rw [hb, compl_empty] at μ
      exact TopManifold.ROrientation.nonempty_of_homeomorph (Homeomorph.Set.univ _) μ
    obtain ⟨G, hG⟩ := NormalSurfaces.Conjugacy.exists_isOfType_of_rOrientation
      (TopManifold.isClosedManifold_iff_isTopologicalManifold.2 ⟨hF, inferInstance, hb⟩) ρ
    exact ⟨G, 0, hG⟩
  -- the double
  have hj := GluedCopies.isGlued_quotient
    (TopManifold.isClosed_boundary_of_forall_exists_chart hF.exists_halfSpace_chart)
  obtain ⟨h₁, h₂, hcov, h₁₂⟩ := id hj
  obtain ⟨ρ, -⟩ := TopManifold.ROrientation.exists_of_glued hF.exists_halfSpace_chart h₁ h₂ hcov
    h₁₂ (h₁.continuous.comp continuous_subtype_val)
    (h₁.injective.comp Subtype.val_injective) (h₂.continuous.comp continuous_subtype_val)
    (h₂.injective.comp Subtype.val_injective) μ
  have : ConnectedSpace (Quotient (GluedCopies.setoid (TopManifold.boundary 2 F))) :=
    connectedSpace_iff_univ.2 (hcov ▸ IsConnected.union
      ⟨_, mem_range_self b, b, ((h₁₂ _ _).2 ⟨rfl, hb⟩).symm⟩
      (isConnected_range h₁.continuous) (isConnected_range h₂.continuous))
  obtain ⟨G, hG⟩ := NormalSurfaces.Conjugacy.exists_isOfType_of_rOrientation
    (TopManifold.isClosedManifold_of_glued hF h₁ h₂ hcov h₁₂) ρ
  -- the smooth model
  obtain ⟨k, c, hinj, hdisj, hc⟩ := exists_circles_boundary hF
  obtain ⟨-, -, P, Φ, -⟩ := NormalSurfaces.Conjugacy.exists_smoothModel hF hj hG c hinj hdisj hc
  obtain ⟨_, W, e, -⟩ :=
    BordismB.exists_bordism_diffeomorph_of_compact (Manifold.Orientation.ofOther P.orientation)
  exact BordismB.exists_isOfType_of_connectedSpace W (e.toHomeomorph.trans Φ)

/-- **Surfaces in 3-manifolds.**  A compact connected topological surface whose product with the
line maps continuously and injectively into an oriented 3-manifold is of some type `(g, n)`. -/
theorem exists_isOfType_of_injective_prod_real [ConnectedSpace F]
    (hF : TopManifold.IsTopologicalManifold 2 F) {M : Type} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M)
    {q : F × ℝ → M} (hq : Continuous q) (hinj : Injective q) :
    ∃ g n, Surface.IsOfType F g n 0 := by
  have := hF.t2Space
  have hcl := TopManifold.isClosed_boundary_of_forall_exists_chart hF.exists_halfSpace_chart
  have hchart : ∀ x : ↥(TopManifold.boundary 2 F)ᶜ,
      ∃ e : OpenPartialHomeomorph ↥(TopManifold.boundary 2 F)ᶜ (EuclideanSpace ℝ (Fin 2)),
        x ∈ e.source := fun x => by
    obtain ⟨Ψ, hΨ⟩ := not_not.1 (mt (hF.mem_boundary_iff x.1).2 x.2)
    refine ⟨Ψ.subtypeRestr (s := ⟨_, hcl.isOpen_compl⟩) ⟨x⟩, ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hΨ
  obtain ⟨ν, hν, hνc⟩ := TopManifold.exists_isLocallyConsistent_of_injective_prod_real hM o hchart
    (g := fun p => q (p.1, p.2)) (by fun_prop) fun p p' h => by
      have h' := Prod.ext_iff.1 (hinj h)
      exact Prod.ext (Subtype.ext h'.1) h'.2
  exact exists_isOfType_of_rOrientation_compl_boundary hF
    ⟨fun x => ⟨ν x, hν x⟩, fun x => by
      obtain ⟨U, hU, hx, z, hz⟩ := hνc x
      exact ⟨U, hU, hx, z, fun y hy => by rw [hz y hy]; exact hν y, hz⟩⟩

end FurtherTheorems.AlexanderNorm
