import Canon.Bridge.Proofs.Slope.SurfaceRatio
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio

/-!
# The ratio of the Euler characteristic and the boundary of a surface

For a surface `S` in the exterior of a tube in the 3-sphere and a slope `r = a / b`, the proofs use
the number `Canon.surfaceRatio`, the quotient `χ(S) / (|∂S| b)` in which `|∂S|` counts the circles
in which `S` meets the boundary torus.  The official ratio `eulerSlopeRatio` counts the components
of the intrinsic boundary of `S`.  The two agree for every properly embedded surface.

## Main results

* `Published2.Links.SurfaceRatio.numBoundaryComponents_eq`: the two numbers of boundary circles
  agree.
* `Published2.Links.SurfaceRatio.eulerSlopeRatio_eq`: the two ratios agree.
* `Published2.Links.SurfaceRatio.hasSurfaceOfSlopeAndRatio_iff`: the surfaces by which the proofs
  read the ratios of a knot have the official ratio.
-/

open Set Topology

namespace Published2.Links.SurfaceRatio

variable {τ : Canon.SolidTorus → Canon.SphereThree} {S : Set (Canon.knotExterior τ)}

/-- For a surface properly embedded in the exterior of a tube in the 3-sphere, the official number
of boundary components of the surface is the number of circles in which it meets the boundary
torus. -/
theorem numBoundaryComponents_eq (hτ : Canon.IsTube τ)
    (hS : Manifold3.IsProperlyEmbeddedSurface S) :
    Surface.numBoundaryComponents S = Canon.numBoundaryCircles hτ S := by
  have := hτ.compactSpace_knotExterior
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hτ.isTopologicalManifoldWithBoundary_knotExterior Canon.manifoldInterior_sphereThree)
  have hrange : TopManifold.boundary 3 (Canon.knotExterior τ) =
      range (hτ.isTubeFamily.boundaryTorus ()) := by
    rw [hM.boundary_eq_other, hτ.manifoldBoundary_knotExterior Canon.manifoldInterior_sphereThree]
  set b := hτ.isTubeFamily.boundaryTorus ()
  have hmem (x : S) : x ∈ TopManifold.boundary 2 S ↔ x.1 ∈ range b := by
    rw [TopManifold.IsProperSubmanifold.mem_boundary_subtype_iff hS, hrange]
  have hb : IsEmbedding (S.restrictPreimage b) :=
    (Canon.StateSurface.isEmbedding_boundaryTorus hτ).restrictPreimage S
  have hf := hb.codRestrict (TopManifold.boundary 2 S) fun t => (hmem _).2 (mem_range_self t.1)
  let e := hf.toHomeomorphOfSurjective fun ⟨x, hx⟩ => by
    obtain ⟨t, ht⟩ := (hmem x).1 hx
    exact ⟨⟨t, show b t ∈ S from ht ▸ x.2⟩, Subtype.ext (Subtype.ext ht)⟩
  refine (Nat.card_congr (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph
    fun y => ?_).toEquiv).symm
  rw [← e.image_symm, image_singleton]
  exact isConnected_singleton

/-- For a surface properly embedded in the exterior of a tube in the 3-sphere and a slope
`r = a / b` in lowest terms, the official ratio `χ(S) / (|∂S| b)` is the ratio of the proofs. -/
theorem eulerSlopeRatio_eq (hτ : Canon.IsTube τ) (hS : Manifold3.IsProperlyEmbeddedSurface S)
    (r : ℚ) : eulerSlopeRatio S r.den = Canon.surfaceRatio hτ S r := by
  rw [eulerSlopeRatio, Canon.surfaceRatio, numBoundaryComponents_eq hτ hS,
    AlgebraicTopology.eulerCharacteristic_eq_other, Int.cast_natCast]

/-- The pairs of a slope `r` and a ratio `x` that the proofs attach to a knot are those for which
some surface of slope `r` in a preferred tube has the official ratio `x`. -/
theorem hasSurfaceOfSlopeAndRatio_iff {K : Set Canon.SphereThree} {r x : ℚ} :
    Canon.HasSurfaceOfSlopeAndRatio K r x ↔ (r : OnePoint ℚ) ∈ Canon.slopesInPreferredTubes K
      fun hτ s => ∃ S, Canon.HasBoundarySlope hτ S s ∧ eulerSlopeRatio S r.den = x := by
  have key {τ : Canon.SolidTorus → Canon.SphereThree} (hτ : Canon.IsTube τ) (s : Canon.Slope)
      (S : Set (Canon.knotExterior τ)) (h : Canon.HasBoundarySlope hτ S s) :
      eulerSlopeRatio S r.den = Canon.surfaceRatio hτ S r :=
    eulerSlopeRatio_eq hτ h.isEssentialSurface.properlyEmbedded.isProperSubmanifold r
  unfold Canon.HasSurfaceOfSlopeAndRatio Canon.slopesInPreferredTubes
  simp only [mem_ofPred_eq]
  refine exists_congr fun τ => exists_congr fun hτ => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact exists_congr fun S => and_congr_right fun h => by rw [key hτ _ S h]

end Published2.Links.SurfaceRatio
