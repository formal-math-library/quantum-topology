/-
Formulas for the vector potential of a magnetic monopole.
-/
import Canon.Published3.Analysis.MonopolePotential
import Canon.Lemmas.Analysis.GaussLinking.AvoidDirection
import Canon.Lemmas.Analysis.GaussLinking.MonopoleCurl
import Canon.Lemmas.Knot.GaussLinking

/-!
# The vector potential of a magnetic monopole

The potential `Published3.monopolePotential a` and its circulation along closed curves: around a
circle of latitude it is the area of the cap around the axis, and around a closed curve that meets
neither string the potentials of two axes have circulations that differ by a multiple of `4π`.
-/

namespace Published3.Monopole

open scoped RealInnerProductSpace Matrix
open Real

/-- Euclidean three-space. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The scalar product with a vector `v`, by the mixed product of the axis, the point and `v`. -/
theorem inner_monopolePotential (a x v : E) :
    ⟪monopolePotential a x, v⟫ =
      Matrix.det (Matrix.of ![⇑a, ⇑x, ⇑v]) / (‖x‖ * (‖a‖ * ‖x‖ + ⟪a, x⟫)) := by
  rw [monopolePotential, real_inner_smul_left, div_eq_inv_mul]
  congr 1
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply, Matrix.det_fin_three]
  ring

/-- The length of a cross product in terms of scalar products. -/
theorem norm_cross_sq (a x : E) :
    ‖(WithLp.toLp 2 (⇑a ⨯₃ ⇑x) : E)‖ ^ 2 = ‖a‖ ^ 2 * ‖x‖ ^ 2 - ⟪a, x⟫ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, cross_apply,
    Real.norm_eq_abs, sq_abs]
  simp
  ring

/-- The length of the axis does not matter. -/
theorem monopolePotential_smul {c : ℝ} (hc : 0 < c) (a x : E) :
    monopolePotential (c • a) x = monopolePotential a x := by
  have h : (WithLp.toLp 2 (⇑(c • a) ⨯₃ ⇑x) : E) = c • WithLp.toLp 2 (⇑a ⨯₃ ⇑x) := by
    ext i
    simp
  rw [monopolePotential, monopolePotential, h, norm_smul, real_inner_smul_left, smul_smul,
    Real.norm_eq_abs, abs_of_pos hc]
  congr 1
  rw [show ‖x‖ * (c * ‖a‖ * ‖x‖ + c * ⟪a, x⟫) = c * (‖x‖ * (‖a‖ * ‖x‖ + ⟪a, x⟫)) by ring,
    mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The scalar product in coordinates. -/
theorem dot3_coords (x y : E) : GaussLinking.dot3 (Knot.coords3 x) (Knot.coords3 y) = ⟪x, y⟫ := by
  simp [GaussLinking.dot3, Knot.coords3_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The length in coordinates. -/
theorem sqrt_dot3_coords (x : E) :
    √(GaussLinking.dot3 (Knot.coords3 x) (Knot.coords3 x)) = ‖x‖ := by
  rw [dot3_coords, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]

/-- For a unit vector as axis, the potential in coordinates. -/
theorem inner_eq_monopole {a : E} (ha : ‖a‖ = 1) (x v : E) :
    ⟪monopolePotential a x, v⟫ =
      GaussLinking.monopole (Knot.coords3 a) (Knot.coords3 x) (Knot.coords3 v) := by
  rw [inner_monopolePotential, GaussLinking.monopole, sqrt_dot3_coords, dot3_coords, ha, one_mul]
  congr 1
  simp [Matrix.det_fin_three, GaussLinking.det3, Knot.coords3_apply]
  ring

/-- The mixed product by the volume form. -/
theorem det_eq_basis_det (a x v : E) :
    Matrix.det (Matrix.of ![⇑a, ⇑x, ⇑v]) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, x, v] := by
  rw [Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]

/-- **An isometry of the space carries the potential to itself**, up to the sign of its
determinant. -/
theorem inner_monopolePotential_isometry (φ : E ≃ₗᵢ[ℝ] E) (a x v : E) :
    ⟪monopolePotential (φ a) (φ x), φ v⟫ =
      LinearMap.det (φ.toLinearEquiv : E →ₗ[ℝ] E) * ⟪monopolePotential a x, v⟫ := by
  rw [inner_monopolePotential, inner_monopolePotential, φ.norm_map, φ.norm_map, φ.inner_map_map,
    det_eq_basis_det, det_eq_basis_det, ← mul_div_assoc, ← Module.Basis.det_comp]
  congr 2
  ext i : 1
  fin_cases i <;> rfl

/-- The circle of latitude at the angle `θ` from the third axis on the unit sphere, run through
counterclockwise seen from above. -/
noncomputable def latitude (θ t : ℝ) : E := !₂[sin θ * cos t, sin θ * sin t, cos θ]

/-- The velocity of the circle of latitude. -/
theorem hasDerivAt_latitude (θ t : ℝ) :
    HasDerivAt (latitude θ) !₂[-(sin θ * sin t), sin θ * cos t, 0] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa [latitude] using (hasDerivAt_cos t).const_mul (sin θ)
  · simpa [latitude] using (hasDerivAt_sin t).const_mul (sin θ)
  · simpa [latitude] using hasDerivAt_const t (cos θ)

/-- The circle of latitude is smooth. -/
theorem contDiff_latitude (θ : ℝ) : ContDiff ℝ 1 (latitude θ) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [latitude] using contDiff_const.mul contDiff_cos
  · simpa [latitude] using contDiff_const.mul contDiff_sin
  · simpa [latitude] using contDiff_const

/-- The points of the circle of latitude have distance one from the origin. -/
theorem norm_latitude (θ t : ℝ) : ‖latitude θ t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [latitude, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination sin θ ^ 2 * sin_sq_add_cos_sq t + sin_sq_add_cos_sq θ

/-- **The circulation is a solid angle**: around the circle of latitude at the angle `θ` from the
axis the potential has the circulation `2π (1 - cos θ)`, the area of the cap of the unit sphere that
the circle bounds around the axis. -/
theorem circulation_latitude {θ : ℝ} (h : cos θ ≠ -1) :
    ∫ t in (0 : ℝ)..2 * π,
        ⟪monopolePotential (EuclideanSpace.single 2 1) (latitude θ t), deriv (latitude θ) t⟫ =
      2 * π * (1 - cos θ) := by
  have h' : 1 + cos θ ≠ 0 := fun h0 => h (by linarith)
  have key : ∀ t, ⟪monopolePotential (EuclideanSpace.single 2 1) (latitude θ t),
      deriv (latitude θ) t⟫ = 1 - cos θ := by
    intro t
    rw [inner_monopolePotential, (hasDerivAt_latitude θ t).deriv, norm_latitude]
    have hi : ⟪(EuclideanSpace.single 2 1 : E), latitude θ t⟫ = cos θ := by
      simp [latitude, EuclideanSpace.inner_single_left]
    rw [hi, div_eq_iff (by simpa using h')]
    simp [Matrix.det_fin_three, latitude]
    linear_combination sin θ ^ 2 * sin_sq_add_cos_sq t + sin_sq_add_cos_sq θ
  simp only [key, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- **The choice of the string**: the potentials of two axes have, around a closed curve that meets
neither string, circulations that differ by an integer multiple of the flux `4π`. -/
theorem circulation_sub_circulation {γ : ℝ → E} {T : ℝ} (hγ : ContDiff ℝ 1 γ) (hT : γ T = γ 0)
    {a b : E} (h₁ : ∀ t, 0 < ‖a‖ * ‖γ t‖ + ⟪a, γ t⟫) (h₂ : ∀ t, 0 < ‖b‖ * ‖γ t‖ + ⟪b, γ t⟫) :
    ∃ k : ℤ, (∫ t in (0 : ℝ)..T, ⟪monopolePotential a (γ t), deriv γ t⟫) -
      ∫ t in (0 : ℝ)..T, ⟪monopolePotential b (γ t), deriv γ t⟫ = k * (4 * π) := by
  have hpos : ∀ {c : E}, (∀ t, 0 < ‖c‖ * ‖γ t‖ + ⟪c, γ t⟫) → 0 < ‖c‖ := fun {c} hc => by
    refine norm_pos_iff.2 ?_
    rintro rfl
    simpa using hc 0
  have hnorm : ∀ {c : E}, 0 < ‖c‖ → ‖‖c‖⁻¹ • c‖ = 1 := fun {c} hc => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hgood : ∀ {c : E}, (∀ t, 0 < ‖c‖ * ‖γ t‖ + ⟪c, γ t⟫) →
      ∀ t, 0 < ‖γ t‖ + ⟪‖c‖⁻¹ • c, γ t⟫ := fun {c} hc t => by
    have hc0 := hpos hc
    have := mul_pos (inv_pos.2 hc0) (hc t)
    rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul, ← real_inner_smul_left] at this
  have hd : ∀ t, deriv (fun t => Knot.coords3 (γ t)) t = Knot.coords3 (deriv γ t) := fun t =>
    (Knot.coords3.hasFDerivAt.comp_hasDerivAt t
      ((hγ.differentiable one_ne_zero) t).hasDerivAt).deriv
  have := GaussLinking.exists_int_integral_monopole_sub (Knot.coords3.contDiff.comp hγ)
    (show Knot.coords3 (γ T) = Knot.coords3 (γ 0) by rw [hT])
    (n := Knot.coords3 (‖a‖⁻¹ • a)) (n' := Knot.coords3 (‖b‖⁻¹ • b))
    (by rw [dot3_coords, real_inner_self_eq_norm_sq, hnorm (hpos h₁), one_pow])
    (by rw [dot3_coords, real_inner_self_eq_norm_sq, hnorm (hpos h₂), one_pow])
    (fun t => by
      rw [Function.comp_apply, sqrt_dot3_coords, dot3_coords]
      exact hgood h₁ t)
    (fun t => by
      rw [Function.comp_apply, sqrt_dot3_coords, dot3_coords]
      exact hgood h₂ t)
  simpa only [← inner_eq_monopole (hnorm (hpos h₁)), ← inner_eq_monopole (hnorm (hpos h₂)), hd,
    Function.comp_def, monopolePotential_smul (inv_pos.2 (hpos h₁)),
    monopolePotential_smul (inv_pos.2 (hpos h₂))] using this

/-- Around the circle of latitude at the angle `θ` every potential whose string misses the circle
has, up to a multiple of the flux, the circulation `2π (1 - cos θ)`. -/
theorem exists_circulation_latitude {θ : ℝ} (h : cos θ ≠ -1) {a : E}
    (ha : ∀ t, 0 < ‖a‖ * ‖latitude θ t‖ + ⟪a, latitude θ t⟫) :
    ∃ k : ℤ, ∫ t in (0 : ℝ)..2 * π, ⟪monopolePotential a (latitude θ t), deriv (latitude θ) t⟫ =
      2 * π * (1 - cos θ) + k * (4 * π) := by
  obtain ⟨k, hk⟩ := circulation_sub_circulation (T := 2 * π) (b := EuclideanSpace.single 2 1)
    (contDiff_latitude θ) (by simp [latitude]) ha fun t => by
      have : -1 < cos θ := lt_of_le_of_ne (neg_one_le_cos θ) (Ne.symm h)
      have hi : ⟪(EuclideanSpace.single 2 1 : E), latitude θ t⟫ = cos θ := by
        simp [latitude, EuclideanSpace.inner_single_left]
      rw [hi, norm_latitude]
      simpa using by linarith
  exact ⟨k, by rw [← hk, circulation_latitude h]; ring⟩

end Published3.Monopole
