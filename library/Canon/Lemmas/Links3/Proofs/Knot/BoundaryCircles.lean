import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Other.Proofs.Knot.SurfaceRatio
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Essential
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Surface.BoundaryComponents

/-!
# Boundary circles of a surface in the exterior of a tube

`Canon.numBoundaryCircles` counts the components of the trace of a surface on the boundary torus of
a tube, `Surface.numBoundaryComponents` the components of the boundary of the surface itself.  For
a surface properly embedded in the exterior the two numbers agree.
-/

open Set Topology

namespace Published3.Links

/-- **Number of boundary circles.** In the exterior of a tube in a 3-manifold without boundary, a
properly embedded surface has as many boundary components as its trace on the boundary torus has
components. -/
theorem numBoundaryCircles_agreement {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {τ : Canon.SolidTorus → X} (hτ : Canon.IsTube τ) {S : Set (Canon.knotExterior τ)}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    Canon.numBoundaryCircles hτ S = Surface.numBoundaryComponents S := by
  have hX : Canon.manifoldInterior 3 X = univ := Canon.manifoldInterior_eq_univ_of_chartedSpace
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hτ.isTopologicalManifoldWithBoundary_knotExterior hX)
  set b := hτ.isTubeFamily.boundaryTorus ()
  have hrange : TopManifold.boundary 3 (Canon.knotExterior τ) = range b := by
    rw [hM.boundary_eq_other, hτ.manifoldBoundary_knotExterior hX]
  have hb : IsEmbedding b := Canon.StateSurface.isEmbedding_boundaryTorus hτ
  have hmem : ∀ x : S, x ∈ TopManifold.boundary 2 S ↔ (x : Canon.knotExterior τ) ∈ range b :=
    fun x => (TopManifold.IsProperSubmanifold.mem_boundary_subtype_iff hS x).trans (by rw [hrange])
  have : CompactSpace ↥(b ⁻¹' S) :=
    isCompact_iff_compactSpace.1 (hS.2.1.preimage hb.continuous).isCompact
  let f : ↥(b ⁻¹' S) → TopManifold.boundary 2 S := fun t => ⟨⟨b t, t.2⟩, (hmem _).2 ⟨t, rfl⟩⟩
  have hf : Continuous f :=
    ((hb.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun s t h => Subtype.ext (hb.injective (congrArg (fun z => (z.1.1 : _)) h)), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := (hmem x).1 hx
    exact ⟨⟨t, Set.mem_preimage.2 (ht.symm ▸ x.2)⟩, Subtype.ext (Subtype.ext ht)⟩
  let φ : ↥(b ⁻¹' S) ≃ₜ TopManifold.boundary 2 S :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf
  exact Nat.card_congr
    { toFun := φ.continuous.connectedComponentsMap
      invFun := φ.symm.continuous.connectedComponentsMap
      left_inv := fun c => by
        obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe c
        exact congrArg _ (φ.symm_apply_apply t)
      right_inv := fun c => by
        obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe c
        exact congrArg _ (φ.apply_symm_apply t) }

end Published3.Links
