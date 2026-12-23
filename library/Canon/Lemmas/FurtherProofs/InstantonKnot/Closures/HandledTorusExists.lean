/-
Tori with handles exist.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphInvariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ConnectedSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorus
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType

/-!
# Tori with handles exist

The connected sum of the torus and the standard surface of genus `h` at a point of the torus both of
whose coordinates lie in the third quadrant is a torus with `h` handles.

## Main results

* `InstantonKnot.exists_isHandledTorus`: tori with handles exist.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- A torus has handles put in. -/
theorem exists_isHandledTorus (h : ℕ) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (_ : Manifold.Orientation (𝓡 2) F) (N : Set (Circle × Circle))
      (J : Circle × Circle → F), IsHandledTorus h N J := by
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := GaugeAnalysis.Closure.exists_euclideanCopy (I := (𝓡 1).prod (𝓡 1))
    (n := 2) (by simp) (Circle × Circle)
  let z : Circle := ⟨⟨-3 / 5, -4 / 5⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num)⟩
  obtain ⟨F, _, _, _, J, hF, hJ, hJd⟩ := exists_connectedSum
    (Surface.isOfType_torus.of_homeomorph e.toHomeomorph)
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard h))) (e (z, z))
  rw [add_comm] at hF
  obtain ⟨-, ⟨eF⟩⟩ := hF.homeomorph_standard_of_isPlanarAt fun x => ⟨_, mem_chart_source _ x⟩
  have := isCompact_iff_compactSpace.1 (Surface.isCompact_standard (h + 1))
  obtain ⟨o⟩ := Manifold.IsOrientableB.of_homeomorph (n := 2)
    ⟨Surface.standardOrientation (h + 1)⟩ eF.symm
  refine ⟨F, inferInstance, inferInstance, inferInstance, o, {(z, z)}, J ∘ e, hF,
    isClosed_singleton, ?_, fun x hx y hy hxy => e.injective (hJ ?_ ?_ hxy), fun x hx => ?_⟩
  · rintro _ rfl
    have h1 : (z : ℂ).re = -3 / 5 := rfl
    have h2 : (z : ℂ).im = -4 / 5 := rfl
    simp only [h1, h2]
    norm_num
  · exact fun h => hx (e.injective h)
  · exact fun h => hy (e.injective h)
  · exact (e.isLocalDiffeomorph x).comp _ _ (hJd _ fun h => hx (e.injective h))

end FurtherProofs.InstantonKnot
