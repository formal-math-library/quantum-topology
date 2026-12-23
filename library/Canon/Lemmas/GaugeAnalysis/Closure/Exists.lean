/-
Every balanced sutured manifold has a closure of large genus with a standard curve.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Loop
import Canon.Lemmas.Sutured.ClosureSurface

/-!
# Closures exist

For a balanced sutured manifold an auxiliary surface of any genus, glued along the annuli, and
a diffeomorphism of the two closed surfaces that fixes a point of it give a closed oriented
manifold with a closure and a standard curve.  If the genus is large, the closure has genus at least
two and a non-separating curve.

## Main results

* `GaugeAnalysis.Closure.exists_closure`: closures with an auxiliary surface of given genus.
* `GaugeAnalysis.Closure.exists_closure_genus_curve`: closures of genus at least two.
-/

open Set
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- A balanced sutured manifold has a closure with an auxiliary surface of given genus and a
standard curve. -/
theorem exists_closure (hγ : γ.IsBalanced) (g : ℕ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y),
        C.genusT = g ∧ InstantonFloer.Admissible.IsStandardCurve C w := by
  have hT := tori_eq_empty_of_meets_annuli hγ.2.2
  obtain ⟨K⟩ := exists_boundaryCollar M
  obtain ⟨d, ⟨B⟩⟩ := exists_bulk K γ g
  obtain ⟨E⟩ := exists_endSurface γ γ.isSide_rPlus d
  obtain ⟨E'⟩ := exists_endSurface γ γ.isSide_rMinus d
  obtain ⟨q, hq, hr⟩ := d.exists_mem_body_forall_ne_rim
  obtain ⟨h, hh, ⟨S⟩⟩ := exists_seam B E E' hγ.2.2 hγ.2.1 q
  have := S.compactSpace hT
  exact ⟨S.Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    S.orientation, S.closure hT, _, rfl, S.isStandardCurve_range_loop hh hT hq hr⟩

/-- **Closures exist.**  A balanced sutured manifold has a closure of genus at least two with a
non-separating curve on the auxiliary surface and a standard curve. -/
theorem exists_closure_genus_curve (hγ : γ.IsBalanced) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y),
        2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧
          InstantonFloer.Admissible.IsStandardCurve C w := by
  obtain ⟨Y, _, _, _, _, _, oY, C, w, hg, hw⟩ := exists_closure γ hγ
    ((AlgebraicTopology.eulerCharacteristic γ.rPlus).toNat + 2)
  obtain ⟨hgenus, hcurve⟩ := C.two_le_genus_and_hasNonseparatingCurve hγ (by omega) (by omega)
  exact ⟨Y, _, _, ‹_›, ‹_›, ‹_›, oY, C, w, hgenus, hcurve, hw⟩

end GaugeAnalysis.Closure
