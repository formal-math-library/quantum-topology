/-
Holomorphic maps preserve the complex orientation.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Holomorphic maps preserve the complex orientation

At an interior point where its differential is injective, a holomorphic map of Riemann surfaces
with boundary preserves the complex orientations, since a complex linear automorphism of the line
has positive determinant.

## Main results

* `SkeinCount.preservesAt_orientation`: the orientation at interior points.
-/

open EuclideanHalfSpace Filter Function Module Set Topology
open BorderedRiemannSurface (IsHolomorphic)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {f : S → T}

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- In the complex coordinates of the charts, the differential of a holomorphic map at an interior
point is complex linear. -/
theorem exists_restrictScalars_eq_mfderiv (hf : IsHolomorphic f) {p : S}
    (hp : (𝓡∂ 2).IsInteriorPoint p) (hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f p) :
    ∃ g : ℂ →L[ℂ] ℂ, ∀ v : EuclideanSpace ℝ (Fin 2),
      planeEquiv (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) = g (planeEquiv v) := by
  set c := chartAt (EuclideanHalfSpace 2) p
  set d := chartAt (EuclideanHalfSpace 2) (f p)
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) f p
  set w : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) p p
  have hF : HasFDerivAt (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p f) D w :=
    hd.hasMFDerivAt.2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hp)
  let g : ℂ → ℂ := toComplex ∘ (d ∘ f ∘ c.symm) ∘ ofComplex
  have hg : HasFDerivAt g (((planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp D).comp
      (planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (planeEquiv w) :=
    HasFDerivAt.comp (g := planeEquiv ∘ writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p f) (planeEquiv w)
      ((planeEquiv.symm_apply_apply w).symm ▸ planeEquiv.hasFDerivAt.comp w hF)
      planeEquiv.symm.hasFDerivAt
  have hS : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)} ∈
      𝓝 (planeEquiv w) := by
    have hw : w ∈ interior (range (𝓡∂ 2)) := hp
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hw
    refine inter_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show 0 < (planeEquiv w).im from hw))
      (((c.isOpen_inter_preimage_symm (d.open_source.preimage hf.1)).preimage
        continuous_ofComplex).mem_nhds ?_)
    have h0 : ofComplex (planeEquiv w) = c p := ofComplex_toComplex (c p)
    rw [mem_preimage, h0]
    refine ⟨c.map_source (mem_chart_source _ p), ?_⟩
    rw [mem_preimage, mem_preimage, c.left_inv (mem_chart_source _ p)]
    exact mem_chart_source _ (f p)
  obtain ⟨g', hg'⟩ := (hf.2 c (chart_mem_atlas _ p) d (chart_mem_atlas _ (f p))).differentiableAt hS
  refine ⟨g', fun v => ?_⟩
  refine (congrArg (planeEquiv ∘ D) (planeEquiv.symm_apply_apply v)).symm.trans ?_
  exact DFunLike.congr_fun (hg.unique (hg'.restrictScalars ℝ)) (planeEquiv v)

/-- **Holomorphic maps preserve orientation** at the interior points where their differential is
injective. -/
theorem preservesAt_orientation (hf : IsHolomorphic f) {p : S} (hp : (𝓡∂ 2).IsInteriorPoint p)
    (hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f p)
    (hi : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p)) :
    (BorderedRiemannSurface.orientation S).PreservesAt (BorderedRiemannSurface.orientation T) f
      p := by
  obtain ⟨g, hg⟩ := exists_restrictScalars_eq_mfderiv hf hp hd
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) f p
  have hdet : 0 ≤ LinearMap.det D.toLinearMap := by
    have h : D.toLinearMap = (planeEquiv.symm.toLinearEquiv : ℂ →ₗ[ℝ] _) ∘ₗ
        (g.toLinearMap.restrictScalars ℝ) ∘ₗ (planeEquiv.toLinearEquiv : _ →ₗ[ℝ] ℂ) :=
      LinearMap.ext fun v =>
        planeEquiv.injective ((hg v).trans (planeEquiv.apply_symm_apply _).symm)
    rw [h]
    refine le_of_le_of_eq ?_ (LinearMap.det_conj (g.toLinearMap.restrictScalars ℝ)
      planeEquiv.symm.toLinearEquiv).symm
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    exact Complex.normSq_nonneg _
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofInjectiveEndo D.toLinearMap hi
  refine ⟨A, fun _ => rfl, (Manifold.Orientation.reindex_finCongr_self A.finrank_eq _).trans
    ((Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2
      (hdet.lt_of_ne' (LinearEquiv.isUnit_det' A).ne_zero))⟩

end SkeinCount
