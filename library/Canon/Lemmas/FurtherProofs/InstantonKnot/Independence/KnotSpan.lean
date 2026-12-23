/-
The summands of instanton knot homology span it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MiddleCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertFibre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Span
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Ungraded

/-!
# The summands of instanton knot homology span it

On the closure of a Seifert map the bundle of the diagonal curve is odd on the capped Seifert
surface.  So the summands of instanton knot homology span it on this closure, and if the closures of
the knot have the same summands, on all of them.

## Main results

* `InstantonKnot.IsSeifertMap.isOddSurface`: the capped Seifert surface is odd.
* `InstantonKnot.IsSeifertMap.exists_knotData`: data on the closure of a Seifert map.
* `InstantonKnot.suturedHomology_le_iSup_khi_of_hasSameSummands`: the summands span.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis.KnotClosure

variable {L : Laws} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K} {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {δ : ℝ}
  {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} {g : ℕ}

/-- **The capped Seifert surface is odd** for the diagonal curve. -/
theorem IsSeifertMap.isOddSurface (h : IsSeifertMap T F δ θ) (hg : Surface.IsOfType F g 1 0) :
    IsOddSurface (range (middleCircle T .id)) (cappedDual T δ θ) (g + 1) where
  contMDiff := h.contMDiff_cappedDual
  norm_eq_one := h.norm_cappedDual
  mfderiv_ne_zero _ hy :=
    mfderiv_ne_zero_of_angularForm_ne_zero (h.angularForm_cappedDual_ne_zero hy)
  isOfType := h.isOfType_cappedDual hg
  isTransverseCurve := h.isTransverseCurve_diagonal
  odd_ncard := by rw [h.ncard_diagonal_inter]; exact odd_one

/-- **Data on the closure of a Seifert map** for which the capped Seifert surface is odd. -/
theorem IsSeifertMap.exists_knotData (L : Laws) (h : IsSeifertMap T F δ θ)
    (hg : Surface.IsOfType F g 1 0) :
    ∃ D : KnotData K, IsOddSurface D.curve D.geometry.cappedDual (g + 1) := by
  have hw : MeetsOddly (seifertClosure h).closure.fibreSurface (range (middleCircle T .id)) :=
    meetsOddly_middleCircle T .id h.preservesOrientation (preserves_seifertClosure h)
  have := connectedSpace_knotClosure (seifertClosure h)
  obtain ⟨a, ⟨d⟩⟩ := L.exists_data
    (.ofClosure (seifertClosure h).closure hw (isCircleMap_cappedDual (seifertClosure h)))
  exact ⟨⟨seifertClosure h, _, hw.isOddCurve, disjoint_middleCircle_inclM T .id, a, d, _, rfl⟩,
    h.isOddSurface hg⟩

/-- Every knot has data for which some capped Seifert surface is odd. -/
theorem exists_isOddSurface (L : Laws)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (D : KnotData K) (g : ℕ), IsOddSurface D.curve D.geometry.cappedDual (g + 1) := by
  obtain ⟨T, F, δ, θ, h⟩ := exists_isSeifertMap K
  obtain ⟨g, hg⟩ := h.isSeifertSurface.1
  obtain ⟨D, hD⟩ := h.exists_knotData L hg
  exact ⟨D, g, hD⟩

/-- **The summands span instanton knot homology**, if the closures of the knot have the same
summands for the grading by the capped Seifert surface and for the trivial one. -/
theorem suturedHomology_le_iSup_khi_of_hasSameSummands
    (hI : ∀ D D' : KnotData K, (Marked.ofKnotData D).HasSameSummands (.ofKnotData D') L ∧
      (Marked.ofKnotData D).ungraded.HasSameSummands (Marked.ofKnotData D').ungraded L)
    (D : KnotData K) :
    D.knotHomology ≤ ⨆ i, D.khi i := by
  obtain ⟨D', g, hD'⟩ := exists_isOddSurface L K
  have := connectedSpace_knotClosure D.geometry
  have := connectedSpace_knotClosure D'.geometry
  have := GaugeAnalysis.finiteDimensional_khi D
  refine suturedHomology_le_iSup_khi (fun i => nonempty_khi_equiv (hI D D').1 i)
    (D.knotHomology_eq ▸ D'.knotHomology_eq ▸ nonempty_suturedHomology_equiv
      (C := D.geometry.closure) D.meetsOddly (C' := D'.geometry.closure) D'.meetsOddly (hI D D').2
      D.orientations D'.orientations) ?_
  simp only [khi_eq]
  exact (D'.knotHomology_eq.trans (D'.orientations.suturedHomology_closure
    (C := D'.geometry.closure) D'.meetsOddly)).le.trans
      (Marked.topEigenspace_le_iSup L (A := .ofKnotData D') hD' D'.orientations _)

end FurtherProofs.InstantonKnot

end
