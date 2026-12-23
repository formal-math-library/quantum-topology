/-
The equation of the four fibres in a ball which shows the picture of a crossing.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusBall

/-!
# The equation in the ball

## Main result

* `FurtherProofs.SkeinTriangle.IsTorusBall.isEquation`: in a ball which shows the picture of a
  crossing, the equation of the four fibres is an equation of the picture.
-/

open FurtherProofs.SingularCube (longArcs mem_longArcs_iff pictureHeight_pos)
open scoped Manifold ContDiff
open Function Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The points over the half of the sphere with positive second coordinate. -/
theorem pillow_apply_one_pos_iff (a b : Circle) :
    0 < (pillow a b : EuclideanSpace ℝ (Fin 3)) 1 ↔ 0 < (b : ℂ).re := by
  rw [pillow, coe_direction (pillowVector_ne_zero a b)]
  exact mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 (pillowVector_ne_zero a b)))

namespace IsTorusBall

variable {B : EuclideanSpace ℝ (Fin 3) → CircleSphere} (hB : IsTorusBall B)
include hB

theorem isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ B :=
  hB.isOrientedBall.2.1.isLocalDiffeomorph hB.isOrientedBall.1

/-- The ball meets the four fibres in the picture. -/
theorem torusEquation_eq_zero_iff (q : EuclideanSpace ℝ (Fin 3)) :
    torusEquation (B q) = 0 ↔ q ∈ longArcs := by
  rw [SkeinTriangle.torusEquation_eq_zero_iff]
  constructor
  · rintro ⟨i, hi⟩
    have h1 := hB.pos q
    rw [← hi] at h1
    fin_cases i
    · exact ((hB.eq_corner_zero_iff q).1 hi.symm).1
    · exact ((hB.eq_corner_one_iff q).1 hi.symm).1
    all_goals exact absurd ((pillow_apply_one_pos_iff _ _).1 h1) (by simp)
  · intro hq
    have h1 : 0 < q 0 ∨ q 0 < 0 := by
      rcases (mem_longArcs_iff q).1 hq with ⟨-, h⟩ | ⟨-, h⟩
      · exact .inl (h ▸ pictureHeight_pos _)
      · exact .inr (h ▸ neg_neg_iff_pos.2 (pictureHeight_pos _))
    rcases h1 with h1 | h1
    · exact ⟨0, ((hB.eq_corner_zero_iff q).2 ⟨hq, h1⟩).symm⟩
    · exact ⟨1, ((hB.eq_corner_one_iff q).2 ⟨hq, h1⟩).symm⟩

/-- **The equation of the four fibres** is an equation of the picture in the ball. -/
theorem isEquation : IsEquation (𝓡 3) longArcs (torusEquation ∘ B) where
  contMDiff := contMDiff_torusEquation.comp hB.isOrientedBall.1
  eq_zero_iff := hB.torusEquation_eq_zero_iff
  surjective q hq := by
    rw [mfderiv_comp q (contMDiff_torusEquation.mdifferentiable (by simp) _)
      (hB.isLocalDiffeomorph.mdifferentiable (by simp) q)]
    exact (surjective_mfderiv_torusEquation ((hB.torusEquation_eq_zero_iff q).2 hq)).comp
      ((hB.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).surjective

end IsTorusBall

end FurtherProofs.SkeinTriangle
