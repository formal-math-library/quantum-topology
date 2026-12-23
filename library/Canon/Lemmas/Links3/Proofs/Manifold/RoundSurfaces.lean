import Canon.Other.Proofs.Lemmas.Knot.Alexander.Roundable
import Canon.Published3.Manifold.UnknottedSphere
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unknotted spheres in space

The proof of Alexander's theorem writes space as `ℂ × ℝ`, which carries no inner product, and calls
a set roundable when a diffeomorphism takes the round sphere onto it.  Officially the unknotted
spheres lie in a Euclidean space.  The two agree for every linear identification of a Euclidean
space with `ℂ × ℝ`.

## Main results

* `Published3.Links.RoundSurfaces.isRoundable_iff`.
-/

namespace Published3.Links.RoundSurfaces

open Canon.Alexander
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A Euclidean space of dimension three has a linear identification with `ℂ × ℝ` that takes the
unit sphere to the round sphere. -/
theorem exists_image_sphere (e : E ≃L[ℝ] ℂ × ℝ) :
    ∃ g : E ≃L[ℝ] ℂ × ℝ, g '' Metric.sphere 0 1 = roundSphere := by
  let m : WithLp 2 (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ
  let i : E ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℝ) := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ _)
    (finCongr (e.trans m.symm).toLinearEquiv.finrank_eq)
  refine ⟨i.toContinuousLinearEquiv.trans m, ?_⟩
  have hi : i '' Metric.sphere 0 1 = Metric.sphere 0 1 := by simp
  refine (Set.image_comp m i _).trans (hi ▸ ?_)
  rw [m.image_eq_preimage_symm]
  ext p
  rw [Set.mem_preimage, mem_sphere_zero_iff_norm,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2]
  simp [roundSphere, sqNorm, m]

/-- **Unknotted spheres** agree, for every linear identification of a Euclidean space with
`ℂ × ℝ`. -/
theorem isRoundable_iff (e : E ≃L[ℝ] ℂ × ℝ) (S : Set (ℂ × ℝ)) :
    IsRoundable S ↔ IsUnknottedSphere (e ⁻¹' S) := by
  obtain ⟨g, hg⟩ := exists_image_sphere e
  constructor
  · rintro ⟨Φ, rfl⟩
    refine ⟨(g.toDiffeomorph.trans Φ).trans e.symm.toDiffeomorph, ?_⟩
    rw [← hg, ← e.image_symm_eq_preimage, ← Set.image_comp, ← Set.image_comp]
    rfl
  · rintro ⟨φ, hφ⟩
    refine ⟨(g.symm.toDiffeomorph.trans φ).trans e.toDiffeomorph, ?_⟩
    rw [← Set.image_preimage_eq S e.surjective, ← hφ, ← hg, ← Set.image_comp, ← Set.image_comp]
    refine Set.image_congr fun x _ => ?_
    exact congrArg (fun y => e (φ y)) (g.symm_apply_apply x)

end Published3.Links.RoundSurfaces
