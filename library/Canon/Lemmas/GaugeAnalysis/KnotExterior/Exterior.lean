/-
The exterior of an oriented tube with two meridional sutures is the exterior of the knot.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Sutures
import Canon.Sutured.KnotExterior

/-!
# Exteriors of tubes as knot exteriors

The exterior of an oriented tube about a knot of a closed oriented 3-manifold, with the sutures
over the parameters `0` and `π`, is the exterior of the knot in the sense of
`Sutured.SuturedManifold.IsKnotExterior`.

## Main results

* `GaugeAnalysis.KnotExterior.isKnotExterior_meridianSutures`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotExterior

attribute [local instance] finrank_real_complex_fact'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1}
  {T : Knot.Tube K} {oM : Manifold.Orientation (𝓡 3) M}

/-- **The exterior of an oriented tube about a knot of a closed oriented 3-manifold is a knot
exterior with two meridional sutures.** -/
theorem isKnotExterior_meridianSutures (hT : T.PreservesOrientation oM) :
    (meridianSutures T oM hT).IsKnotExterior K Shell.val oM :=
  ⟨T, Shell.isEmbedding_val, Shell.contMDiff_val, preserves_val, Shell.range_val, rfl, rfl,
    fun i => ⟨sutureParam i, image_suture hT i⟩⟩

end GaugeAnalysis.KnotExterior

end
