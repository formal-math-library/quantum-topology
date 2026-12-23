import Canon.Knot.SphereUnknot
import Canon.Lemmas.Knot.GreatCircleDisc

/-!
# The great circle of the hemisphere is the standard unknot

The great circle that bounds the hemisphere `x₃ = 0`, `x₂ ≥ 0` of the 3-sphere, taken as a knot by
the curve `t ↦ (cos t, sin t, 0, 0)`, covers the standard unknot `Knot.sphereUnknot`.
-/

namespace Published3.Links

/-- **The unknot of the 3-sphere.** The points of the great circle
`SeifertSurface.GreatCircleDisc.unknot` are exactly those of the standard unknot. -/
theorem carrier_greatCircle_eq_sphereUnknot :
    SeifertSurface.GreatCircleDisc.unknot.carrier = Knot.sphereUnknot := by
  rw [SeifertSurface.GreatCircleDisc.carrier_unknot]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    constructor <;> rw [SeifertSurface.Hemisphere.knot_apply] <;> rfl
  · rintro ⟨h2, h3⟩
    have hx := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
    rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_four, h2, h3] at hx
    have hz : ‖(⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      simpa [← sq] using hx.symm
    obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) =
        ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
    refine ⟨z, Subtype.ext ?_⟩
    rw [SeifertSurface.Hemisphere.knot_apply, hz]
    ext i
    fin_cases i
    exacts [rfl, rfl, h2.symm, h3.symm]

end Published3.Links
