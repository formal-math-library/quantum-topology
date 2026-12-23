/-
Closures of sutured manifolds with auxiliary surfaces of any genus.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Exists

/-!
# The genera of closures

The auxiliary surface of a closure of a balanced sutured manifold may have any genus.

## Main result

* `InstantonKnot.exists_closure_genusT`
-/

open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Closures of any genus exist**, with a standard curve. -/
theorem exists_closure_genusT {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} (hγ : γ.IsBalanced) (g : ℕ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y), C.genusT = g ∧
        InstantonFloer.Admissible.IsStandardCurve C w := by
  have hT := GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hγ.2.2
  obtain ⟨K⟩ := GaugeAnalysis.Closure.exists_boundaryCollar M
  obtain ⟨d, ⟨B⟩⟩ := GaugeAnalysis.Closure.exists_bulk K γ g
  obtain ⟨E⟩ := GaugeAnalysis.Closure.exists_endSurface γ γ.isSide_rPlus d
  obtain ⟨E'⟩ := GaugeAnalysis.Closure.exists_endSurface γ γ.isSide_rMinus d
  obtain ⟨q, hq, hr⟩ := d.exists_mem_body_forall_ne_rim
  obtain ⟨h, hh, ⟨S⟩⟩ := GaugeAnalysis.Closure.exists_seam B E E' hγ.2.2 hγ.2.1 q
  have := S.compactSpace hT
  exact ⟨S.Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    S.orientation, S.closure hT, _, rfl, S.isStandardCurve_range_loop hh hT hq hr⟩

end FurtherProofs.InstantonKnot
