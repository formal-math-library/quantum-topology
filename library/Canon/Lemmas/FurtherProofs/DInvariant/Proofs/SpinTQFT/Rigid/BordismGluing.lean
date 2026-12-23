import Canon.Lemmas.Bordism.GluingMaps
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Gluing spin structures of bordisms

A gluing of bordisms is a seam cover by its two pieces, and the adapted frames of the middle
manifold at the two ends have one image.  So structures with one restriction to the middle glue,
uniquely up to a change of marks fixed on the frames of the ends.
-/

open Set Function Filter Topology Manifold Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

variable {m : ℕ}

namespace IsGluing

open _root_.BordismB.IsGluing

variable {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  (h : IsGluing W₁ W₂ X j₁ j₂)

include h

/-- The inclusion of the first piece preserves orientation, also at the seam. -/
theorem preserves_left : W₁.orientation.Preserves X.orientation j₁ := by
  intro w
  by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
  · have hinj : Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ w) := h.injective_mfderiv_left w
    refine Orientation.preservesAt_of_mem_closure (h.contMDiff_left.of_le (by simp) w)
      ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := EuclideanSpace ℝ (Fin (m + 1)))
        (f := (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) from
          mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ w).toLinearMap)).1 hinj⟩ ?_
    obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hw
    have hc : Continuous fun s : ℝ => W₁.outCollar (halfLineMk s, y) :=
      W₁.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const)
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    refine h.preservesAt_left _ fun hmem => ?_
    obtain ⟨y', hy'⟩ := (mem_outSeam_iff W₁ _).1 hmem
    have h1 := congrArg halfLineCoord (Prod.mk.inj (W₁.injective_outCollar hy')).1
    rw [halfLineCoord_mk_of_nonneg hs.le, halfLineCoord_mk_of_nonneg le_rfl] at h1
    exact hs.ne' h1
  · exact h.preservesAt_left w hw

/-- The inclusion of the second piece preserves orientation, also at the seam. -/
theorem preserves_right : W₂.orientation.Preserves X.orientation j₂ := by
  intro w
  by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
  · have hinj : Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ w) := h.injective_mfderiv_right w
    refine Orientation.preservesAt_of_mem_closure (h.contMDiff_right.of_le (by simp) w)
      ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := EuclideanSpace ℝ (Fin (m + 1)))
        (f := (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) from
          mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ w).toLinearMap)).1 hinj⟩ ?_
    obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
    have hc : Continuous fun s : ℝ => W₂.inCollar (halfLineMk s, y) :=
      W₂.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const)
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    refine h.preservesAt_right _ fun hmem => ?_
    obtain ⟨y', hy'⟩ := (mem_inSeam_iff W₂ _).1 hmem
    have h1 := congrArg halfLineCoord (Prod.mk.inj (W₂.injective_inCollar hy')).1
    rw [halfLineCoord_mk_of_nonneg hs.le, halfLineCoord_mk_of_nonneg le_rfl] at h1
    exact hs.ne' h1
  · exact h.preservesAt_right w hw

end IsGluing

end FurtherProofs.DInvariant.BordismB
