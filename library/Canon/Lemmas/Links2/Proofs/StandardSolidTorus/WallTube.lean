import Canon.Other.Proofs.Lemmas.Manifold.Surgery.WallTube
import Canon.Published2.StandardSolidTorus

/-!
# The solid torus around the horizontal unit circle

The proofs use a solid torus around the unit circle of the horizontal plane whose cross-section is
an ellipse with half axes `η` and `1 + η`, `Canon.WallTube.solid η`.  The official solid torus
`Published2.StandardSolidTorus.solidTorus 1 η` has a round cross-section of radius `η`.  For every
`η > 0` the linear map that stretches the vertical direction by `(1 + η) / η` takes the official one
onto the other.

## Main results

* `Published2.Links.StandardSolidTorus.mem_solidTorus_iff`: the official solid torus in coordinates.
* `Published2.Links.StandardSolidTorus.image_solidTorus`: stretched it is the one of the proofs.
-/

open Canon.WallTube (axisCoord meridianCoord solid)

namespace Published2.Links.StandardSolidTorus

open _root_.Published2.StandardSolidTorus (solidTorus)

/-- The distance to a point of the horizontal plane. -/
private theorem dist_sq {x c : EuclideanSpace ℝ (Fin 3)} (hc : c 2 = 0) :
    dist x c ^ 2 = ‖axisCoord x - axisCoord c‖ ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply]
  simp [Real.dist_eq, hc, axisCoord, sq]

/-- The norm of a point of the horizontal plane. -/
private theorem norm_axisCoord {c : EuclideanSpace ℝ (Fin 3)} (hc : c 2 = 0) :
    ‖axisCoord c‖ = ‖c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Complex.sq_norm, Complex.normSq_apply]
  simp [hc, axisCoord, sq]

/-- The points of the official solid torus are those whose distances from the vertical axis and from
the horizontal plane lie in a disc. -/
theorem mem_solidTorus_iff {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ solidTorus R r ↔ (‖axisCoord x‖ - R) ^ 2 + x 2 ^ 2 ≤ r ^ 2 := by
  have hcpt : IsCompact {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = R ∧ x 2 = 0} := by
    have h : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = R ∧ x 2 = 0} =
        Metric.sphere 0 R ∩ {x | x 2 = 0} := by
      ext y; simp
    rw [h]
    exact (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  rw [solidTorus, hcpt.cthickening_eq_biUnion_closedBall hr]
  simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop]
  constructor
  · rintro ⟨c, ⟨rfl, hc⟩, hd⟩
    refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg hd 2)
    rw [dist_sq hc, ← norm_axisCoord hc, ← sq_abs]
    gcongr
    exact abs_norm_sub_norm_le _ _
  · intro h
    obtain ⟨u, hu, hxu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ axisCoord x = ‖axisCoord x‖ * u := by
      exact ⟨Complex.exp (Complex.arg (axisCoord x) * Complex.I), Complex.norm_exp_ofReal_mul_I _,
        (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    have hc : axisCoord !₂[R * u.re, R * u.im, 0] = R * u := by
      apply Complex.ext <;> simp [axisCoord]
    refine ⟨!₂[R * u.re, R * u.im, 0], ⟨?_, by simp⟩, ?_⟩
    · rw [← norm_axisCoord (by simp), hc, norm_mul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hR]
    · rw [← sq_le_sq₀ dist_nonneg hr, dist_sq (by simp), hc]
      nth_rw 1 [hxu]
      rwa [← sub_mul, norm_mul, hu, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]

/-- The linear map that stretches the vertical direction of `ℝ³`. -/
def stretch (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, x 1, c * x 2]

/-- **The solid torus of the proofs is a stretched official one**: the linear map that stretches the
vertical direction by `(1 + η) / η` takes the official solid torus of radii `1` and `η` onto it. -/
theorem image_solidTorus {η : ℝ} (hη : 0 < η) :
    stretch ((1 + η) / η) '' solidTorus 1 η = solid η := by
  have h1 : 0 < 1 + η := by linarith
  have hx (x : EuclideanSpace ℝ (Fin 3)) : x ∈ solid η ↔
      (‖axisCoord x‖ - 1) ^ 2 + (η / (1 + η) * x 2) ^ 2 ≤ η ^ 2 := by
    have e : ‖meridianCoord η x‖ ^ 2 * η ^ 2 =
        (‖axisCoord x‖ - 1) ^ 2 + (η / (1 + η) * x 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, meridianCoord]
      field_simp
    rw [← e, mul_le_iff_le_one_left (by positivity), sq_le_one_iff₀ (norm_nonneg _)]
    rfl
  ext x
  rw [hx]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_solidTorus_iff zero_le_one hη.le] at hy
    refine le_of_eq_of_le ?_ hy
    have : η / (1 + η) * ((1 + η) / η * y 2) = y 2 := by field_simp
    simp [stretch, axisCoord, this]
  · intro h
    refine ⟨stretch (η / (1 + η)) x, ?_, ?_⟩
    · rw [mem_solidTorus_iff zero_le_one hη.le]
      simpa [stretch, axisCoord] using h
    · ext i
      have : (1 + η) / η * (η / (1 + η) * x 2) = x 2 := by field_simp
      fin_cases i <;> simp [stretch, this]

end Published2.Links.StandardSolidTorus
