import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.FrameSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleDiagrams

/-!
# The cores and the longitude

The longitude of a frame in the coordinates of a tube is the meridian of its knot, so the lower
circles with the cores and the longitude are a diagram of the ambient manifold.  For a rational
homology sphere their matrix of intersection numbers is therefore non-singular.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.isTransversePair_coreLongitude`: the
  systems are transverse.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.det_coreLongitude_ne_zero`: the matrix is
  non-singular.
-/

open scoped Manifold ContDiff Real ComplexConjugate

open Set Function Manifold3 Manifold3.TunnelFilling HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery
  FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}

/-- The lower circles are transverse to the cores and the longitude. -/
theorem isTransversePair_coreLongitude (F : TriangleFrame S t) :
    IsTransversePair F.lower F.coreLongitude := fun k l s u e => by
  have h0 := F.crosses_lower_axes.2 k l s u e
  rw [crossingSign]
  rcases lt_or_gt_of_ne h0 with h' | h'
  · rw [sign_neg h']; decide
  · rw [sign_pos h']; decide

variable [Nonempty S] {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {K : Knot.Link (𝓡 3) N 1} {T : Knot.Tube K}
  {φ : Fin t → E3 → N} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → N}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {a₀ θ₀ R : ℝ}

/-- **The matrix of the cores and the longitude is non-singular** in a rational homology sphere. -/
theorem det_coreLongitude_ne_zero {F : TriangleFrame S t}
    (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus)
    (h : SurfaceCollar oN T φ oX C) (hT : T.PreservesOrientation oN)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (F.lower k)))
    (hN : IsRationalHomologySphere (𝓡 3) N) :
    (intersectionMatrix F.lower F.coreLongitude).det ≠ 0 := by
  set FF := Filling.meridian hT
  have hlon : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross R := fun u =>
    mem_cross.2 (Or.inr ⟨0, by simpa using H.pos⟩)
  obtain ⟨hr, hf⟩ := H.image_curve_eq FF.det (f := fun _ => a₀) (c := fun u => (u, (0 : ℝ)))
    (σ := fun θ => ((θ - θ₀) / (2 * π), (0 : ℝ))) hlon
    ((Surjective.range_comp (f := fun θ : ℝ => (θ - θ₀) / (2 * π))
      (fun u => ⟨θ₀ + u * (2 * π), by field_simp; ring⟩) fun u => (u, (0 : ℝ))))
    (fun θ => by
      simp only [slopePoint, torusPlane, torusCoord]
      congr 1
      refine Prod.ext ?_ ?_
      · push_cast
        ring
      · push_cast
        congr 2
        field_simp
        ring)
  rw [← F.range_longitude] at hr
  have hb := F.isCurveFamily_coreLongitude
  have hem : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.coreLongitude k) := fun k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [coreLongitude, Fin.snoc_last]
      exact F.isSmoothEmbedding_longitude
    | cast i =>
      simp only [coreLongitude, Fin.snoc_castSucc]
      exact (F.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  obtain ⟨hp, hD⟩ := H.upperSystem h hφ FF continuous_const
    (hgt := fun _ => 0) (fun _ => continuous_const) (fun _ _ => rfl)
    (a := 1 / 2) (by norm_num) (by norm_num) (fun _ _ => by simp)
    (γ := graphCircle F.longitudeChart 0) F.isSmoothEmbedding_longitude.contMDiff.continuous
    hr hf
  have hbase : F.base ∉ circleSet F.coreLongitude := by
    rw [TriangleFrame.circleSet_coreLongitude]
    rintro (hm | hm)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
      exact F.base_outside (Or.inl (mem_iUnion.2 ⟨i, _, by simp, hs⟩))
    · obtain ⟨u, hu⟩ := hm
      exact F.base_outside (Or.inr ⟨_, mem_cross.2 (Or.inr ⟨0, by
        simpa using half_pos F.radius_pos⟩), hu⟩)
  have hdisj : Pairwise fun i j =>
      Disjoint (range (F.coreLongitude i)) (range (F.coreLongitude j)) :=
    F.disjoint_snoc (fun _ _ => ⟨(_, 0), by simp, rfl⟩)
      fun u => ⟨(Complex.arg (u : ℂ) / (2 * Real.pi), 0), F.longitude_mem_cross _, rfl⟩
  have d := h.isComplexDiagram FF hφ hH hoS hΦ F.lower_isSmoothEmbedding hem F.lower_disjoint
    hdisj F.lower_isPreconnected hp hαD hD F.crosses_lower_axes.2
    (w := F.base) (fun e => e.elim F.base_notMem hbase)
  exact det_ne_zero_of_isRationalHomologySphere (z := F.base)
    ⟨F.lower_isSmoothEmbedding, F.lower_disjoint, F.lower_isPreconnected, F.base_notMem⟩
    ⟨hem, hdisj, hp, hbase⟩ (isTransversePair_coreLongitude F) d hN

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
