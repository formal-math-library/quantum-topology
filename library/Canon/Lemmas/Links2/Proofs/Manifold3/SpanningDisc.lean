/-
Spanning discs are the locally bicollared essential discs of compact 3-manifolds.
-/
import Canon.Bridge.Proofs.NormalSurface.SpanningDisc
import Canon.Bridge.Proofs.Surface.Piece
import Canon.Lemmas.TopManifold.Basic

/-!
# Spanning discs and essential discs

A spanning disc is a properly embedded disc, locally bicollared, whose rim is not null-homotopic in
the boundary surface.  An essential disc is an embedded disc that meets the boundary in its rim,
which bounds no disc there.  In a surface a simple closed curve is null-homotopic exactly when it
bounds a disc, so in a compact 3-manifold the spanning discs are the locally bicollared essential
discs.

## Main results

* `Published2.Links.Manifold3.isSpanningDisc_iff_isEssentialDisc`: the two notions agree.
-/

open Set Topology Metric

namespace Published2.Links.Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- In a 3-manifold an embedded disc whose boundary circle is its part on the boundary is, when
locally bicollared, a properly embedded surface. -/
theorem isProperlyEmbeddedSurface_of_isProperDisc
    (hM : TopManifold.IsTopologicalManifold 3 M) {D : Set M}
    (hD : Manifold3.IsProperDisc D) (hb : Canon.IsLocallyBicollared D) :
    Canon.IsProperlyEmbeddedSurface D := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  obtain ⟨hc, -, hch, hbd⟩ := Manifold3.isProperSurface_of_isProperDisc hD
  have hsurf : Canon.IsTopologicalManifoldWithBoundary 2 D := ⟨inferInstance, inferInstance, hch⟩
  refine ⟨hc.isClosed, hsurf, ?_, hb⟩
  rw [← TopManifold.boundary_eq_other_of_other hsurf, ← hbd, hM.boundary_eq_other,
    Subtype.image_preimage_coe]

/-- In a 3-manifold the boundary circle of a properly embedded disc that bounds no disc in the
boundary is not null-homotopic there. -/
theorem isNontrivialSimpleClosedCurve_of_not_boundsDisk
    (hM : TopManifold.IsTopologicalManifold 3 M) {D : Set M} (hD : Manifold3.IsProperDisc D)
    (hno : ¬ Surface.BoundsDisk (Subtype.val ⁻¹' D : Set (Canon.manifoldBoundary 3 M))) :
    Canon.IsNontrivialSimpleClosedCurve
      (Subtype.val ⁻¹' D : Set (Canon.manifoldBoundary 3 M)) := by
  obtain ⟨f, hf, rfl, hfB⟩ := hD
  rw [hM.boundary_eq_other] at hfB
  have hrim : ∀ u : Circle, f ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ ∈
      Canon.manifoldBoundary 3 M := fun u => hfB.superset (Circle.norm_coe u)
  let c : C(Circle, Canon.manifoldBoundary 3 M) :=
    ⟨fun u => ⟨_, hrim u⟩, (hf.continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have := hM.t2Space
  have hc : Function.Injective c := fun u v h =>
    Circle.ext (Subtype.mk.inj (hf.injective (congrArg Subtype.val h)))
  have hrange : range c = Subtype.val ⁻¹' range f := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_range_self _
    · rintro ⟨z, hz⟩
      have hz1 : ‖(z : ℂ)‖ = 1 := hfB.subset (show f z ∈ _ from hz ▸ x.2)
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, Subtype.ext hz⟩
  refine ⟨c, (c.continuous.isClosedEmbedding hc).isEmbedding, hrange, fun hn => hno ?_⟩
  have hsurf : Canon.IsTopologicalManifoldWithBoundary 2 (Canon.manifoldBoundary 3 M) :=
    hM.boundary_eq_other ▸ hM.isTopologicalManifold_boundary.toOther
  exact hrange ▸ Manifold3.boundsDisk_range_of_nullhomotopic hsurf hc hn

/-- **Spanning discs and essential discs.**  A subset of a topological space is a spanning disc
exactly when the space is a compact 3-manifold with boundary and the subset is an essential disc
of it that is locally bicollared. -/
theorem isSpanningDisc_iff_isEssentialDisc {D : Set M} :
    Canon.IsSpanningDisc D ↔ TopManifold.IsTopologicalManifold 3 M ∧ CompactSpace M ∧
      Canon.IsLocallyBicollared D ∧ Manifold3.IsEssentialDisc D := by
  refine ⟨fun h => ⟨.ofOther h.1.1, h.1.2, h.2.1.isLocallyBicollared, h.isEssentialDisc⟩, ?_⟩
  rintro ⟨hM, hc, hb, hD, hno⟩
  rw [hM.boundary_eq_other] at hno
  exact ⟨⟨hM.toOther, hc⟩, isProperlyEmbeddedSurface_of_isProperDisc hM hD hb,
    (Manifold3.isProperDisc_iff_isProperSurface.1 hD).2.map Homeomorph.symm,
    isNontrivialSimpleClosedCurve_of_not_boundsDisk hM hD hno⟩

end Published2.Links.Manifold3
