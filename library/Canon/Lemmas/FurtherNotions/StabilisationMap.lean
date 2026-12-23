import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck

/-!
# The neck of the example of a stabilised diagram

In the coordinate `z` of the sphere at infinity, `z = 1 / ζ`, the map `ζ ↦ ε ζ` of the sphere into the
torus is `w = ε / z`.
-/

noncomputable section

namespace FurtherNotions

open FloerAnalysis.StabilisationExample Canon.Models.RiemannSphereOnePoint

/-- Where the map of the old summand is defined and the coordinate `z` at infinity is too, the
coordinate of its value in the torus is `ε / z`. -/
theorem torusCoordinate_oldMap {ε : ℝ} (hε : 0 < ε) {x : OnePoint ℂ} (hx : x ∈ (oldMap hε).source)
    (hz : x ∈ chartInfty.source) : torusCoordinate (oldMap hε x) = ε / chartInfty x := by
  obtain ⟨ζ, rfl, hζ⟩ := (mem_oldMap_source hε x).1 hx
  have h0 : ζ ≠ 0 := by
    rintro rfl
    simp [chartInfty_source] at hz
  rw [oldMap_coe, torusCoordinate.right_inv
    (closedBall_subset_target (mem_closedBall_zero_iff.2 hζ.le)), chartInfty_apply,
    sphereInv_coe_of_ne h0, chartZero_coe, div_inv_eq_mul]

end FurtherNotions
