/-
Annuli that differ by a reflection.
-/
import Canon.Lemmas.DefectTQFT.FRS.RoundSpherePair
import Canon.Lemmas.FurtherTheory.FRSGluing.SphereMaps
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.FurtherNotions.SurfaceGluing.CutAlongCircles

/-!
# Annuli that differ by a reflection

An embedding of the annulus in an oriented surface that preserves orientation does not preserve it
after the reflection `(x, y, z) ↦ (x, -y, z)`.

## Main results

* `FurtherNotions.SurfaceGluing.exists_not_isOrientedAt_flip`: it reverses orientation somewhere.
-/

open BordismB Manifold
open DefectTQFT.RoundSphere (S2 ofSpace sqLength)
open DefectTQFT.RoundSheets (flip flip_ofSpace ofSpace_spacePoint reverses_flip spacePoint
  sqLength_spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SurfaceGluing

/-- The reflection in coordinates. -/
theorem spacePoint_flip (u : S2) :
    spacePoint (flip u) = ((spacePoint u).1, -(spacePoint u).2.1, (spacePoint u).2.2) := by
  have h := sqLength_spacePoint u
  conv_lhs => rw [← ofSpace_spacePoint u, flip_ofSpace (h.symm ▸ one_pos)]
  exact FurtherTheory.FRSGluing.spacePoint_ofSpace_of_sqLength (by simpa [sqLength] using h)

/-- The reflected annulus reverses orientation somewhere. -/
theorem exists_not_isOrientedAt_flip {M : ClosedOrientedManifold 2} {F G : S2 → M.carrier} {ε : ℝ}
    (hε : 0 < ε)
    (hF : ∀ u, |height u| < ε → IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := M) F u)
    (h : ∀ u, |height u| < ε → G u = F (flip u)) :
    ∃ u, |height u| < ε ∧
      ¬ IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := M) G u := by
  let u : S2 := ofSpace (1, 0, 0)
  have hs : sqLength ((1, 0, 0) : ℝ × ℝ × ℝ) = 1 := by norm_num [sqLength]
  have hu : |height u| < ε := by
    rw [height, FurtherTheory.FRSGluing.spacePoint_ofSpace_of_sqLength hs, abs_zero]
    exact hε
  have hf : flip u = u := (flip_ofSpace (hs.symm ▸ one_pos)).trans (by simp [u])
  refine ⟨u, hu, fun hG => ?_⟩
  obtain ⟨hd, hp⟩ := hF (flip u) (hf.symm ▸ hu)
  refine hG.2.not_neg ((hp.neg_neg.comp (reverses_flip u) (hd.mdifferentiableAt (by simp))
    (flip.mdifferentiable (by simp) u)).congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_lt FurtherTheory.FRSGluing.continuous_height.abs
    continuous_const).mem_nhds hu] with v hv using (h v hv).symm

end FurtherNotions.SurfaceGluing

end
