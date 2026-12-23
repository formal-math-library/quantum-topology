/-
Twists of the solid torus, and the standard tube of the great circle of the 3-sphere.
-/
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Topology.LocalDegree

/-!
# Twists of the solid torus and the standard tube of the great circle

* `Knot.solidTorusTwist k`: the self-map `(z, w) ↦ (z, z ^ k * w)` of the solid torus
  `Circle × Metric.closedBall (0 : ℂ) 1`; it is a surjective embedding that preserves the core
  circle.
* `Knot.image_sphereTube_core`: the standard tube `Knot.sphereTube` maps the core circle of the
  solid torus onto the great circle `Sphere3.greatCircle`.
* `Knot.toCircle_eq_of_coe_eq_sphereTube`: the projection `Sphere3.toCircle` of the complement of
  the great circle sends the point `sphereTube (z, w)` with `|w| = 1` to `w`.
* `Knot.sphereTubeCone`: the map `(r, θ, x, y) ↦ r • sphereTube (exp (iθ), x + iy)` of `ℝ⁴`, in
  coordinates; `Knot.isOrientationPreservingAt_sphereTubeCone`: it has local degree one at the
  points with `r > 0` (its Jacobian determinant is `r³ / 4`), and
  `Knot.not_isOrientationPreservingAt_sphereTubeCone`: not at the points with `r < 0`.
-/

open Topology Metric

namespace Knot

/-- The `k`-fold twist `(z, w) ↦ (z, z ^ k * w)` of the solid torus: it fixes the core circle and
turns the disc over `z` by the angle of `z ^ k`. -/
noncomputable def solidTorusTwist (k : ℤ) (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    Circle × Metric.closedBall (0 : ℂ) 1 :=
  (p.1, ⟨((p.1 ^ k : Circle) : ℂ) * (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 p.2.2⟩)

/-- The twist of the solid torus is a topological embedding. -/
theorem isEmbedding_solidTorusTwist (k : ℤ) : IsEmbedding (solidTorusTwist k) := by
  have hc : Continuous (solidTorusTwist k) := by
    unfold solidTorusTwist
    refine Continuous.prodMk continuous_fst (Continuous.subtype_mk ?_ _)
    have hz : Continuous fun q : Circle × Metric.closedBall (0 : ℂ) 1 => q.1 ^ k :=
      (continuous_zpow k).comp continuous_fst
    exact (continuous_subtype_val.comp hz).mul (continuous_subtype_val.comp continuous_snd)
  have hi : Function.Injective (solidTorusTwist k) := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ h
    have h1 : z = z' := congrArg Prod.fst h
    subst h1
    have h2 : ((z ^ k : Circle) : ℂ) * (w : ℂ) = ((z ^ k : Circle) : ℂ) * (w' : ℂ) :=
      congrArg (fun x : Circle × Metric.closedBall (0 : ℂ) 1 => (x.2 : ℂ)) h
    have h3 : (w : ℂ) = (w' : ℂ) := mul_left_cancel₀ (Circle.coe_ne_zero _) h2
    rw [Subtype.ext h3]
  exact (hc.isClosedEmbedding hi).isEmbedding

/-- The twist of the solid torus is surjective: the twist by `-k` undoes it. -/
theorem surjective_solidTorusTwist (k : ℤ) : Function.Surjective (solidTorusTwist k) := by
  rintro ⟨z, w⟩
  refine ⟨solidTorusTwist (-k) (z, w), Prod.ext rfl (Subtype.ext ?_)⟩
  show ((z ^ k : Circle) : ℂ) * (((z ^ (-k) : Circle) : ℂ) * (w : ℂ)) = (w : ℂ)
  rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
    one_mul]

/-- The twist of the solid torus maps the core circle onto itself. -/
theorem image_solidTorusTwist_core (k : ℤ) :
    solidTorusTwist k '' {p | (p.2 : ℂ) = 0} = {p | (p.2 : ℂ) = 0} := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨⟨z', w'⟩, hw', h1⟩
    have hw0 : (w' : ℂ) = 0 := hw'
    have h2 : (w : ℂ) = ((z' ^ k : Circle) : ℂ) * (w' : ℂ) :=
      (congrArg (fun x : Circle × Metric.closedBall (0 : ℂ) 1 => (x.2 : ℂ)) h1).symm
    show (w : ℂ) = 0
    rw [h2, hw0, mul_zero]
  · intro hw
    have hw0 : (w : ℂ) = 0 := hw
    refine ⟨(z, w), hw, ?_⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    show ((z ^ k : Circle) : ℂ) * (w : ℂ) = (w : ℂ)
    rw [hw0, mul_zero]

/-- The standard tube maps the core circle of the solid torus onto the great circle
`x₂ = x₃ = 0` of the 3-sphere. -/
theorem image_sphereTube_core :
    sphereTube '' {p | (p.2 : ℂ) = 0} = Sphere3.greatCircle := by
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    constructor <;> simp [sphereTube, hw']
  · rintro ⟨h2, h3⟩
    have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hsq := Sphere3.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
    rw [hx, h2, h3] at hsq
    have h01 : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by linarith
    have hz : (⟨x.1 0, x.1 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h01, Real.sqrt_one]
    refine ⟨(⟨⟨x.1 0, x.1 1⟩, hz⟩, ⟨0, by simp⟩), rfl, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [sphereTube, tubeRadius, h2, h3]

/-- The projection of the complement of the great circle to the unit circle (the direction of
the last two coordinates) sends a point `sphereTube (z, w)` with `w` of modulus one to `w`. -/
theorem toCircle_eq_of_coe_eq_sphereTube (x : ↥(Sphere3.greatCircleᶜ)) (z w : Circle)
    (hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      sphereTube (z, ⟨(w : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩)) :
    Sphere3.toCircle x = w := by
  have h2 : x.1.1 2 = (w : ℂ).re / 2 := by
    rw [hx]
    simp [sphereTube]
  have h3 : x.1.1 3 = (w : ℂ).im / 2 := by
    rw [hx]
    simp [sphereTube]
  have h4 : x.1.1 2 ^ 2 + x.1.1 3 ^ 2 = 1 / 4 := by
    rw [h2, h3]
    have hc := circle_re_sq_add_im_sq w
    nlinarith
  apply Circle.ext
  show ((Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2))⁻¹ : ℝ) * (⟨x.1.1 2, x.1.1 3⟩ : ℂ) = (w : ℂ)
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h4, hs, h2, h3]
  apply Complex.ext <;> simp <;> ring

/-- The map `(r, θ, x, y) ↦ r • sphereTube (exp (iθ), x + iy)` of `ℝ⁴`, the cone over the standard
tube of the great circle read in the angle of the circle and the coordinates of the disc, given
by its coordinates `(r ρ cos θ, r ρ sin θ, r x / 2, r y / 2)` with `ρ = √(1 - (x² + y²) / 4)`. -/
noncomputable def sphereTubeCone (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[u 0 * (√(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) * Real.cos (u 1)),
    u 0 * (√(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) * Real.sin (u 1)), u 0 * (u 2 / 2), u 0 * (u 3 / 2)]

/-- The cone over the standard tube, in coordinates. -/
theorem smul_coe_sphereTube (u : EuclideanSpace ℝ (Fin 4))
    (h : (⟨u 2, u 3⟩ : ℂ) ∈ closedBall (0 : ℂ) 1) :
    u 0 • (sphereTube (Circle.exp (u 1), ⟨⟨u 2, u 3⟩, h⟩) : EuclideanSpace ℝ (Fin 4)) =
      sphereTubeCone u := by
  ext i
  fin_cases i <;>
    simp [sphereTube, sphereTubeCone, tubeRadius, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- The cone over the standard tube is continuous. -/
theorem continuous_sphereTubeCone : Continuous sphereTubeCone := by
  unfold sphereTubeCone
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The Jacobian matrix of the cone over the standard tube. -/
noncomputable def sphereTubeConeJacobian (u : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![√(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) * Real.cos (u 1),
      -(u 0 * (√(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) * Real.sin (u 1))),
      -(u 0 * u 2 * Real.cos (u 1) / (4 * √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4))),
      -(u 0 * u 3 * Real.cos (u 1) / (4 * √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4)));
    √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) * Real.sin (u 1),
      u 0 * (√(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) * Real.cos (u 1)),
      -(u 0 * u 2 * Real.sin (u 1) / (4 * √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4))),
      -(u 0 * u 3 * Real.sin (u 1) / (4 * √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4)));
    u 2 / 2, 0, u 0 / 2, 0;
    u 3 / 2, 0, 0, u 0 / 2]

/-- The Jacobian determinant of the cone over the standard tube at `(r, θ, x, y)` is `r³ / 4`. -/
theorem det_sphereTubeConeJacobian (u : EuclideanSpace ℝ (Fin 4)) (h : u 2 ^ 2 + u 3 ^ 2 < 4) :
    (sphereTubeConeJacobian u).det = u 0 ^ 3 / 4 := by
  have hq : 0 < 1 - (u 2 ^ 2 + u 3 ^ 2) / 4 := by linarith
  have hρ : 0 < √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) := Real.sqrt_pos.2 hq
  have hρ2 : √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) ^ 2 = 1 - (u 2 ^ 2 + u 3 ^ 2) / 4 :=
    Real.sq_sqrt hq.le
  have hcs := Real.cos_sq_add_sin_sq (u 1)
  unfold sphereTubeConeJacobian
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove]
  generalize √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) = ρ at hρ hρ2 ⊢
  generalize Real.cos (u 1) = c at hcs ⊢
  generalize Real.sin (u 1) = s at hcs ⊢
  field_simp
  linear_combination (4 * u 0 ^ 3 * ρ ^ 2 + u 0 ^ 3 * (u 2 ^ 2 + u 3 ^ 2)) * hcs +
    4 * u 0 ^ 3 * hρ2

/-- The coordinates of the cone over the standard tube are differentiable, with the rows of the
Jacobian matrix as derivatives. -/
theorem hasFDerivAt_sphereTubeCone_apply (u : EuclideanSpace ℝ (Fin 4))
    (h : u 2 ^ 2 + u 3 ^ 2 < 4) (i : Fin 4) :
    HasFDerivAt (fun v => sphereTubeCone v i)
      (∑ j, sphereTubeConeJacobian u i j • EuclideanSpace.proj (𝕜 := ℝ) j) u := by
  have hq : 0 < 1 - (u 2 ^ 2 + u 3 ^ 2) / 4 := by linarith
  have hρ : 0 < √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4) := Real.sqrt_pos.2 hq
  have hp : ∀ k : Fin 4, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => v k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) u := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hq' : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => 1 - (v 2 ^ 2 + v 3 ^ 2) / 4)
      (-(u 2 / 2) • EuclideanSpace.proj (𝕜 := ℝ) 2 -
        (u 3 / 2) • EuclideanSpace.proj (𝕜 := ℝ) 3) u :=
    (((hasFDerivAt_const (1 : ℝ) u).sub
      ((((hp 2).pow 2).add ((hp 3).pow 2)).mul_const (4⁻¹ : ℝ))).congr_fderiv (by
        ext v
        simp
        ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
          simp [div_eq_mul_inv])
  have hsq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => √(1 - (v 2 ^ 2 + v 3 ^ 2) / 4))
      (-(u 2 / (4 * √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4))) • EuclideanSpace.proj (𝕜 := ℝ) 2 -
        (u 3 / (4 * √(1 - (u 2 ^ 2 + u 3 ^ 2) / 4))) • EuclideanSpace.proj (𝕜 := ℝ) 3) u :=
    (hq'.sqrt hq.ne').congr_fderiv (by
      ext v
      simp
      field_simp
      ring)
  have hcos : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => Real.cos (v 1))
      (-Real.sin (u 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) u := (hp 1).cos
  have hsin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => Real.sin (v 1))
      (Real.cos (u 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) u := (hp 1).sin
  fin_cases i
  · exact ((hp 0).mul (hsq.mul hcos)).congr_fderiv (by
      ext v
      simp [sphereTubeConeJacobian, Fin.sum_univ_four]
      field_simp
      ring)
  · exact ((hp 0).mul (hsq.mul hsin)).congr_fderiv (by
      ext v
      simp [sphereTubeConeJacobian, Fin.sum_univ_four]
      field_simp
      ring)
  · exact ((hp 0).mul ((hp 2).mul_const (2⁻¹ : ℝ))).congr_fderiv (by
      ext v
      simp [sphereTubeConeJacobian, Fin.sum_univ_four]
      ring)
  · exact ((hp 0).mul ((hp 3).mul_const (2⁻¹ : ℝ))).congr_fderiv (by
      ext v
      simp [sphereTubeConeJacobian, Fin.sum_univ_four]
      ring)

/-- The cone over the standard tube has local degree one at the points `(r, θ, x, y)` with
`r > 0` and `x² + y² < 4`. -/
theorem isOrientationPreservingAt_sphereTubeCone {u : EuclideanSpace ℝ (Fin 4)} (h0 : 0 < u 0)
    (h : u 2 ^ 2 + u 3 ^ 2 < 4) : IsOrientationPreservingAt sphereTubeCone u := by
  refine EuclideanSpace.isOrientationPreservingAt_of_hasFDerivAt_apply
    (hasFDerivAt_sphereTubeCone_apply u h)
    (Filter.Eventually.of_forall fun y => continuous_sphereTubeCone.continuousAt) ?_
  rw [det_sphereTubeConeJacobian u h]
  positivity

/-- The cone over the standard tube does not have local degree one at the points `(r, θ, x, y)`
with `r < 0` and `x² + y² < 4`: there it reverses orientation. -/
theorem not_isOrientationPreservingAt_sphereTubeCone {u : EuclideanSpace ℝ (Fin 4)}
    (h0 : u 0 < 0) (h : u 2 ^ 2 + u 3 ^ 2 < 4) : ¬ IsOrientationPreservingAt sphereTubeCone u := by
  refine EuclideanSpace.not_isOrientationPreservingAt_of_hasFDerivAt_apply
    (hasFDerivAt_sphereTubeCone_apply u h) ?_
  rw [det_sphereTubeConeJacobian u h]
  have : u 0 ^ 3 < 0 := Odd.pow_neg ⟨1, by norm_num⟩ h0
  linarith

end Knot
