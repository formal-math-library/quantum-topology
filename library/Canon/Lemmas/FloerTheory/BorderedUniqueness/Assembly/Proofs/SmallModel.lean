/-
Bordered structures carried along homeomorphisms.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.OrientationTransport
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Carried bordered structures

A bordered structure of a manifold with boundary goes along a homeomorphism onto a Hausdorff space
with charts in the half space to a bordered structure for the boundary of that space.  This takes
questions on bordered manifolds to the lowest universe.

## Main results

* `FloerTheory.BorderedUniqueness.isBorderedStructure_of_homeomorph`: the carried structure.
-/

open scoped Manifold
open Set Metric BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **A homeomorphism carries a bordered structure** to one with the boundary of the other
space. -/
theorem isBorderedStructure_of_homeomorph {Q : Type} [TopologicalSpace Q] [T2Space Q]
    [ChartedSpace (EuclideanHalfSpace 3) Q] (G : M ≃ₜ Q) {φ : ℝ × ℝ → M}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    IsBorderedStructure ((𝓡∂ 3).boundary Q) (G ∘ φ) where
  isTopologicalManifold := hφ.isTopologicalManifold.of_homeomorph G
  compactSpace := have := hφ.compactSpace; G.compactSpace
  connectedSpace := have := hφ.connectedSpace; G.surjective.connectedSpace G.continuous
  orientable := by
    obtain ⟨o⟩ := hφ.orientable
    let g : ↥(TopManifold.manifoldInterior 3 M) ≃ₜ ↥(TopManifold.manifoldInterior 3 Q) :=
      G.subtype fun x =>
        ⟨fun h hn hb => h ((TopManifold.preimage_boundary G).subset hb),
          fun h hn hb => h ((TopManifold.preimage_boundary G).superset hb)⟩
    obtain ⟨ρ, -⟩ := TopManifold.ROrientation.exists_of_isLocallyConsistent
      (fun x => (o.toFun x).val) (fun x => (o.toFun x).span_eq_top) fun x => by
        obtain ⟨e, hx, het, r, hr, μ, -, hμ⟩ := o.locally_consistent x
        exact ⟨e.symm '' ball (e x) r,
          e.isOpen_image_symm_of_subset_target isOpen_ball (het ▸ subset_univ _),
          ⟨e x, mem_ball_self hr, e.left_inv hx⟩, μ, hμ⟩
    obtain ⟨ρ'⟩ := TopManifold.ROrientation.nonempty_of_homeomorph g ρ
    exact SolidTorus.nonempty_orientation_of_rOrientation (fun x => by
      obtain ⟨e, he, -⟩ := o.locally_consistent (g.symm x)
      exact ⟨g.symm.toOpenPartialHomeomorph.trans e, by simpa using he⟩) ρ'
  boundary_eq := TopManifold.boundary_eq_modelBoundary
  continuous := G.continuous.comp hφ.continuous
  range_eq := by
    rw [range_comp, hφ.range_eq, ← TopManifold.boundary_eq_modelBoundary,
      TopManifold.image_boundary, TopManifold.boundary_eq_modelBoundary]
  apply_eq_iff x y := G.injective.eq_iff.trans (hφ.apply_eq_iff x y)

end FloerTheory.BorderedUniqueness

end
