/-
The areas of curves in the plane with boundary on the unit circle.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ClassArea
import Canon.Lemmas.SkeinCount.UnitDiscArea

/-!
# Areas in the plane

## Main result

* `SkeinCount.exists_area_plane`: the areas of the relative classes of the plane and the unit
  circle.
-/

open AlgebraicTopology Metric Set SingularSubdivision
open Canon.Models.CayleyDisc (Surface val)
open SkeinsOnBranes.Disc (contMDiff_val)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

/-- The closed disc has positive area. -/
theorem area_disc_pos : 0 < Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation Surface)
    (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) val Manifold.FlatKahlerPlane.symplectic.toFun) :=
  Real.pi_pos.trans_eq SkeinsOnBranes.Disc.integral_area.symm

/-- **Areas in the plane.**  The area of a curve with boundary on the unit circle is additive in its
class, and the disc has positive area. -/
theorem exists_area_plane :
    ∃ a : relativeHomology ℤ (univ : Set ℂ) (sphere 0 1) (subset_univ _) 2 →+ ℝ,
    (∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [BorderedRiemannSurface S] [CompactSpace S] (u : S → ℂ) (A), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u →
        HasClass (sphere 0 1) u A → Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
          (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) u Manifold.FlatKahlerPlane.symplectic.toFun) =
            a A) ∧
    ∀ D, HasClass (sphere 0 1) val D → 0 < a D := by
  have hr : range (fun z : Circle => (z : ℂ)) = sphere 0 1 := by
    ext z
    exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  obtain ⟨a, ha⟩ := exists_area_hom Manifold.FlatKahlerPlane.symplectic isSmoothRetract_self
    isSmoothRetract_circle ⟨Topology.IsEmbedding.subtypeVal, Manifold.contMDiff_circle_coe,
      HigherBord.injective_mfderiv_circle_coe⟩
    (Manifold.form_eq_zero_of_finrank_lt (finrank_euclideanSpace_fin.trans_lt one_lt_two) _) hr
  exact ⟨a, ha, fun D hD => ha Surface val D contMDiff_val hD ▸ area_disc_pos⟩

end SkeinCount
