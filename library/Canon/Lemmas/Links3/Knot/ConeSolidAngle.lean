/-
The solid angle of a cone over a closed curve.
-/
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.LinkingPotential
import Canon.Lemmas.Manifold.SolidAngle

/-!
# The solid angle of a cone over a closed curve

The solid angle of one ruling of a cone is a monopole potential
(`Published3.SolidAngle.integral_ruling`), so that the solid angle of the cone is the integral of
that potential along the curve (`Published3.SolidAngle.integral_cone_eq_monopole`).  Modulo the full
solid angle it does not depend on the apex (`Published3.SolidAngle.coe_integral_cone_eq`).
-/

open MeasureTheory Set GaussLinking Knot

namespace Published3.SolidAngle

/-- The solid angle form in the coordinates `Knot.coords3`. -/
theorem solidAngleForm_eq (y u v : EuclideanSpace ℝ (Fin 3)) :
    Manifold.solidAngleForm y ![u, v] =
      (4 * Real.pi)⁻¹ * gaussIntegrand (coords3 u) (coords3 v) (coords3 y) := by
  rw [Manifold.SolidAngle.apply_eq_det, gaussIntegrand, sqrt_dot3_coords3_eq_norm,
    Matrix.det_fin_three, mul_inv, mul_assoc, div_eq_inv_mul]
  congr 2
  simp [det3, coords3_apply]
  ring

/-- The identity behind the primitive of the density of a cone. -/
theorem coneDensity_identity {r ρ A m u w : ℝ} (hρ : 0 < ρ) (h : 0 < A * ρ + m)
    (hu : r * u = ρ ^ 2 - m) (hw : r * w = m - A ^ 2) :
    (2 * r * (ρ * (A * ρ + m)) - r ^ 2 * (u / ρ * (A * ρ + m) + ρ * (A * (u / ρ) + w))) /
      (ρ * (A * ρ + m)) ^ 2 = r / ρ ^ 3 := by
  have h' := h.ne'
  have hρ' := hρ.ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have e : r ^ 2 * (u / ρ * (A * ρ + m) + ρ * (A * (u / ρ) + w)) =
      r * ((ρ ^ 2 - m) / ρ * (A * ρ + m) + A * (ρ ^ 2 - m) + ρ * (m - A ^ 2)) := by
    rw [← hu, ← hw]
    field_simp
    ring
  rw [e]
  field_simp
  ring

/-- A primitive of the density `r / |a + r b|³` of the solid angle of a cone. -/
theorem hasDerivAt_coneDensity {a b : ℝ × ℝ × ℝ} {r : ℝ} (h0 : a + r • b ≠ 0)
    (h : 0 < Real.sqrt (dot3 a a) * Real.sqrt (dot3 (a + r • b) (a + r • b)) +
      dot3 a (a + r • b)) :
    HasDerivAt (fun r : ℝ => r ^ 2 / (Real.sqrt (dot3 (a + r • b) (a + r • b)) *
      (Real.sqrt (dot3 a a) * Real.sqrt (dot3 (a + r • b) (a + r • b)) + dot3 a (a + r • b))))
      (r / Real.sqrt (dot3 (a + r • b) (a + r • b)) ^ 3) r := by
  have hy : HasDerivAt (fun r : ℝ => a + r • b) b r := by
    simpa using ((hasDerivAt_id r).smul_const b).const_add a
  have hpos := dot3_self_pos h0
  have hρpos : 0 < Real.sqrt (dot3 (a + r • b) (a + r • b)) := Real.sqrt_pos.2 hpos
  have hD := (hasDerivAt_sqrt_dot3_self hy hpos).fun_mul
    (((hasDerivAt_sqrt_dot3_self hy hpos).const_mul (Real.sqrt (dot3 a a))).fun_add
      (hasDerivAt_dot3_const (n := a) hy))
  refine (((hasDerivAt_id r).fun_pow 2).fun_div hD (mul_pos hρpos h).ne').congr_deriv ?_
  rw [← coneDensity_identity hρpos h (u := dot3 (a + r • b) b) (w := dot3 a b)]
  · simp
  · rw [Real.sq_sqrt hpos.le]
    simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [Real.sq_sqrt]
    · simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- The scalar product in the coordinates `Knot.coords3`. -/
theorem dot3_coords3 (u v : EuclideanSpace ℝ (Fin 3)) :
    dot3 (coords3 u) (coords3 v) = inner ℝ u v := by
  simp [dot3, coords3_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- A point `x` is off the segment from `p` to `q` if and only if it is not `p` or `q` and `p` and
`q` are not seen from `x` in opposite directions. -/
theorem notMem_segment_iff {p q x : EuclideanSpace ℝ (Fin 3)} : x ∉ segment ℝ p q ↔
    0 < ‖p - x‖ * ‖q - x‖ + inner ℝ (p - x) (q - x) := by
  have hcs : -(‖p - x‖ * ‖q - x‖) ≤ inner ℝ (p - x) (q - x) :=
    neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  constructor
  · intro h
    have hp : p - x ≠ 0 := fun e => h (by rw [sub_eq_zero.1 e]; exact left_mem_segment ℝ _ _)
    by_contra hc
    have e : inner ℝ (p - x) (q - x) = -(‖p - x‖ * ‖q - x‖) := by linarith
    have hq : q - x ≠ 0 := fun e => h (by rw [sub_eq_zero.1 e]; exact right_mem_segment ℝ _ _)
    rw [InnerProductGeometry.inner_eq_neg_mul_norm_iff_angle_eq_pi hp hq,
      InnerProductGeometry.angle_eq_pi_iff] at e
    obtain ⟨-, s, hs, e⟩ := e
    have h1 : 0 < 1 - s := by linarith
    refine h ⟨-s / (1 - s), 1 / (1 - s), div_nonneg (by linarith) h1.le, by positivity, ?_, ?_⟩
    · field_simp
      ring
    · have hq : q = x + s • (p - x) := by rw [← e]; abel
      rw [hq]
      ext i
      simp
      field_simp
      ring
  · rintro h ⟨a, b, ha, hb, hab, e⟩
    have h1 : a • (p - x) + b • (q - x) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, e, ← add_smul, hab, one_smul, sub_self]
    rcases hb.eq_or_lt with rfl | hb
    · have ha' : a = 1 := by linarith
      rw [ha', zero_smul, one_smul, add_zero] at h1
      simp [h1] at h
    · have h2 : q - x = (-(a / b)) • (p - x) := by
        rw [← inv_smul_smul₀ hb.ne' (q - x), eq_neg_of_add_eq_zero_right h1, smul_neg, smul_smul,
          neg_smul]
        congr 2
        field_simp
      have h3 : ‖q - x‖ = a / b * ‖p - x‖ := by
        rw [h2, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      rw [h3, h2, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
      nlinarith

/-- The solid angle of one ruling of a cone is the monopole potential of the direction of the
apex. -/
theorem integral_ruling {p q x : EuclideanSpace ℝ (Fin 3)} (h : x ∉ segment ℝ p q)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ r in (0 : ℝ)..1, Manifold.solidAngleForm (p + r • (q - p) - x) ![q - p, r • v] =
      (4 * Real.pi)⁻¹ *
        monopole (‖p - x‖⁻¹ • coords3 (p - x)) (coords3 (q - x)) (coords3 v) := by
  have hpx : p - x ≠ 0 := fun e => h (by rw [sub_eq_zero.1 e]; exact left_mem_segment ℝ _ _)
  have hpx' : ‖p - x‖ ≠ 0 := norm_ne_zero_iff.2 hpx
  set a := coords3 (p - x) with ha
  set b := coords3 (q - p) with hb
  have hy : ∀ r : ℝ, coords3 (p + r • (q - p) - x) = a + r • b := fun r => by
    rw [ha, hb, ← map_smul, ← map_add]
    congr 1
    abel
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, x ∉ segment ℝ p (p + r • (q - p)) := fun r hr hx =>
    h ((convex_segment p q).segment_subset (left_mem_segment ℝ _ _)
      (by rw [segment_eq_image']; exact ⟨r, hr, rfl⟩) hx)
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < Real.sqrt (dot3 a a) *
      Real.sqrt (dot3 (a + r • b) (a + r • b)) + dot3 a (a + r • b) := fun r hr => by
    have := notMem_segment_iff.1 (hmem r hr)
    rwa [← hy, ha, sqrt_dot3_coords3_eq_norm, sqrt_dot3_coords3_eq_norm, dot3_coords3]
  have hne : ∀ r ∈ Icc (0 : ℝ) 1, a + r • b ≠ 0 := fun r hr e => by
    have := hpos r hr
    simp [e, dot3] at this
  have key : ∫ r in (0 : ℝ)..1, r / Real.sqrt (dot3 (a + r • b) (a + r • b)) ^ 3 =
      1 / (‖q - x‖ * (‖p - x‖ * ‖q - x‖ + dot3 a (coords3 (q - x)))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hasDerivAt_coneDensity (hne r (by rwa [uIcc_of_le zero_le_one] at hr))
        (hpos r (by rwa [uIcc_of_le zero_le_one] at hr)))]
    · have e1 : a + (1 : ℝ) • b = coords3 (q - x) := by
        rw [← hy]
        congr 1
        simp
      rw [e1, ha, sqrt_dot3_coords3_eq_norm, sqrt_dot3_coords3_eq_norm]
      simp
    · refine ContinuousOn.intervalIntegrable fun r hr => ContinuousAt.continuousWithinAt ?_
      rw [uIcc_of_le zero_le_one] at hr
      have hc : Continuous fun r : ℝ => a + r • b := by fun_prop
      exact continuousAt_id.div
        ((Real.continuous_sqrt.comp (continuous_dot3 hc hc)).pow 3).continuousAt
        (pow_pos (Real.sqrt_pos.2 (dot3_self_pos (hne r hr))) 3).ne'
  have hint : ∀ r : ℝ, Manifold.solidAngleForm (p + r • (q - p) - x) ![q - p, r • v] =
      (4 * Real.pi)⁻¹ * det3 b (coords3 v) a *
        (r / Real.sqrt (dot3 (a + r • b) (a + r • b)) ^ 3) := fun r => by
    rw [solidAngleForm_eq, hy, map_smul, ← hb, gaussIntegrand, mul_assoc, mul_div_assoc']
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul, key, mul_assoc, monopole, sqrt_dot3_coords3_eq_norm]
  have e1 : coords3 (q - x) = a + b := by
    rw [ha, hb, ← map_add]
    congr 1
    abel
  have h1 : 0 < ‖p - x‖ * ‖q - x‖ + dot3 a (coords3 (q - x)) := by
    rw [ha, dot3_coords3]
    exact notMem_segment_iff.1 h
  have hq : ‖q - x‖ ≠ 0 := norm_ne_zero_iff.2 fun e => h (by
    rw [sub_eq_zero.1 e]
    exact right_mem_segment ℝ _ _)
  have h2 : dot3 (‖p - x‖⁻¹ • a) (coords3 (q - x)) = ‖p - x‖⁻¹ * dot3 a (coords3 (q - x)) := by
    simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h3 : det3 (‖p - x‖⁻¹ • a) (coords3 (q - x)) (coords3 v) =
      ‖p - x‖⁻¹ * det3 b (coords3 v) a := by
    rw [e1]
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h2, h3]
  have h4 : ‖q - x‖ + ‖p - x‖⁻¹ * dot3 a (coords3 (q - x)) =
      ‖p - x‖⁻¹ * (‖p - x‖ * ‖q - x‖ + dot3 a (coords3 (q - x))) := by
    field_simp
  rw [h4]
  have h1' := h1.ne'
  field_simp

/-- A direction in which the monopole potential is defined along the curve is the direction of the
apex of a cone that misses the point. -/
theorem exists_apex_iff {K : ℝ → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)} :
    (∃ p, ∀ t, x ∉ segment ℝ p (K t)) ↔ ∃ n : ℝ × ℝ × ℝ, dot3 n n = 1 ∧
      ∀ t, 0 < Real.sqrt (dot3 (coords3 (K t) - coords3 x) (coords3 (K t) - coords3 x)) +
        dot3 n (coords3 (K t) - coords3 x) := by
  constructor
  · rintro ⟨p, h⟩
    have hpx : ‖p - x‖ ≠ 0 := norm_ne_zero_iff.2 fun e => h 0 (by
      rw [sub_eq_zero.1 e]
      exact left_mem_segment ℝ _ _)
    refine ⟨coords3 (‖p - x‖⁻¹ • (p - x)), ?_, fun t => ?_⟩
    · rw [dot3_coords3, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    · rw [← map_sub, sqrt_dot3_coords3_eq_norm, dot3_coords3, real_inner_smul_left]
      have h1 := notMem_segment_iff.1 (h t)
      have h2 : ‖K t - x‖ + ‖p - x‖⁻¹ * inner ℝ (p - x) (K t - x) =
          ‖p - x‖⁻¹ * (‖p - x‖ * ‖K t - x‖ + inner ℝ (p - x) (K t - x)) := by
        field_simp
      rw [h2]
      positivity
  · rintro ⟨n, hn, h⟩
    obtain ⟨v, rfl⟩ : ∃ v, coords3 v = n := ⟨!₂[n.1, n.2.1, n.2.2], by simp [coords3_apply]⟩
    rw [dot3_coords3, real_inner_self_eq_norm_sq,
      pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero] at hn
    refine ⟨x + v, fun t => notMem_segment_iff.2 ?_⟩
    have := h t
    rw [← map_sub, sqrt_dot3_coords3_eq_norm, dot3_coords3] at this
    rwa [add_sub_cancel_left, hn, one_mul]

/-- The solid angle of a cone over a closed curve is the integral along the curve of the monopole
potential of the direction of the apex. -/
theorem integral_cone_eq_monopole {K : ℝ → EuclideanSpace ℝ (Fin 3)}
    {p x : EuclideanSpace ℝ (Fin 3)} (h : ∀ t, x ∉ segment ℝ p (K t)) :
    ∫ t in (0 : ℝ)..2 * Real.pi, ∫ r in (0 : ℝ)..1,
        Manifold.solidAngleForm (p + r • (K t - p) - x) ![K t - p, r • deriv K t] =
      (4 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        monopole (‖p - x‖⁻¹ • coords3 (p - x)) (coords3 (K t - x)) (coords3 (deriv K t)) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => integral_ruling (h t) _

/-- The solid angle of a cone that misses the point, modulo `1`, is the solid angle modulo `4π` of
the library divided by `4π`. -/
theorem coe_integral_cone_eq {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {p x : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, x ∉ segment ℝ p (K t)) : ((∫ t in (0 : ℝ)..2 * Real.pi, ∫ r in (0 : ℝ)..1,
      Manifold.solidAngleForm (p + r • (K t - p) - x) ![K t - p, r • deriv K t] : ℝ) :
        UnitAddCircle) =
      AddCircle.equivAddCircle (4 * Real.pi) 1 (by positivity) one_ne_zero (solidAngleAt K x) := by
  have hpx : ‖p - x‖ ≠ 0 := norm_ne_zero_iff.2 fun e => h 0 (by
    rw [sub_eq_zero.1 e]
    exact left_mem_segment ℝ _ _)
  have hn : dot3 (‖p - x‖⁻¹ • coords3 (p - x)) (‖p - x‖⁻¹ • coords3 (p - x)) = 1 := by
    rw [← map_smul, dot3_coords3, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hg : ∀ t, 0 < Real.sqrt (dot3 (coords3 (K t) - coords3 x) (coords3 (K t) - coords3 x)) +
      dot3 (‖p - x‖⁻¹ • coords3 (p - x)) (coords3 (K t) - coords3 x) := fun t => by
    rw [← map_smul, ← map_sub, sqrt_dot3_coords3_eq_norm, dot3_coords3, real_inner_smul_left]
    have h1 := notMem_segment_iff.1 (h t)
    have h2 : ‖K t - x‖ + ‖p - x‖⁻¹ * inner ℝ (p - x) (K t - x) =
        ‖p - x‖⁻¹ * (‖p - x‖ * ‖K t - x‖ + inner ℝ (p - x) (K t - x)) := by
      field_simp
    rw [h2]
    positivity
  have h0 : coords3 (K (2 * Real.pi)) = coords3 (K 0) := by
    rw [show K (2 * Real.pi) = K 0 by simpa using hp 0]
  have hK' : ContDiff ℝ 1 fun t => coords3 (K t) := coords3.contDiff.comp hK
  rw [solidAngleAt, solidAngle_eq_coe hK' h0 hn hg,
    AddCircle.equivAddCircle_apply_mk, integral_cone_eq_monopole h]
  simp only [deriv_coords3_comp_eq, map_sub]
  congr 1
  ring

/-- Every point off a closed continuously differentiable curve is missed by a cone over it. -/
theorem exists_apex {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ t, K t ≠ x) : ∃ p, ∀ t, x ∉ segment ℝ p (K t) := by
  obtain ⟨n, hn, h, -, -⟩ := exists_good_direction (x := fun u => coords3 (K u) - coords3 x)
    ((coords3.contDiff.comp hK).sub contDiff_const)
    (fun u => sub_ne_zero.2 fun e => hx u (coords3_injective e)) dot3_e₁ dot3_e₁
  exact exists_apex_iff.2 ⟨n, hn, h⟩

/-- The unit circle of the plane `z = 0`, seen from the point `(0, 0, -h)` of its axis, has the
solid angle `(1 - h / √(1 + h²)) / 2` as a fraction of the full one. -/
theorem solidAngleAt_circle (h : ℝ) :
    AddCircle.equivAddCircle (4 * Real.pi) 1 (by positivity) one_ne_zero
        (solidAngleAt (fun t => !₂[Real.cos t, Real.sin t, 0]) !₂[0, 0, -h]) =
      (((1 - h / Real.sqrt (1 + h ^ 2)) / 2 : ℝ) : UnitAddCircle) := by
  set K : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[Real.cos t, Real.sin t, 0] with hKdef
  have hK : ContDiff ℝ 1 fun t => coords3 (K t) := by
    simp only [hKdef, coords3_apply, Matrix.cons_val]
    exact Real.contDiff_cos.prodMk (Real.contDiff_sin.prodMk contDiff_const)
  have hsub (t : ℝ) : coords3 (K t) - coords3 !₂[0, 0, -h] = (Real.cos t, Real.sin t, h) := by
    simp [hKdef, coords3_apply]
  have hd (t : ℝ) : deriv (fun t => coords3 (K t)) t = (-Real.sin t, Real.cos t, 0) := by
    have : (fun t => coords3 (K t)) = fun t => (Real.cos t, Real.sin t, (0 : ℝ)) := by
      funext t
      simp [hKdef, coords3_apply]
    rw [this]
    exact ((Real.hasDerivAt_cos t).prodMk ((Real.hasDerivAt_sin t).prodMk
      (hasDerivAt_const t 0))).deriv
  have hs (t : ℝ) : Real.sqrt (dot3 (Real.cos t, Real.sin t, h) (Real.cos t, Real.sin t, h)) =
      Real.sqrt (1 + h ^ 2) := by
    congr 1
    simp only [dot3]
    linarith [Real.sin_sq_add_cos_sq t]
  have hpos : 0 < Real.sqrt (1 + h ^ 2) + h := by
    have := Real.lt_sqrt_of_sq_lt (x := -h) (y := 1 + h ^ 2) (by nlinarith)
    linarith
  have hρ : 0 < Real.sqrt (1 + h ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [solidAngleAt, solidAngle_eq_coe (n := (0, 0, 1)) hK (by simp [hKdef]) (by simp [dot3])
    fun t => by rw [hsub, hs]; simpa [dot3] using hpos]
  have hint (t : ℝ) : monopole (0, 0, 1) (coords3 (K t) - coords3 !₂[0, 0, -h])
      (deriv (fun t => coords3 (K t)) t) = 1 - h / Real.sqrt (1 + h ^ 2) := by
    rw [hsub, hd, monopole, hs]
    have h1 : det3 (0, 0, 1) (Real.cos t, Real.sin t, h) (-Real.sin t, Real.cos t, 0) = 1 := by
      simp only [det3]
      linarith [Real.sin_sq_add_cos_sq t]
    have h2 : dot3 (0, 0, 1) (Real.cos t, Real.sin t, h) = h := by simp [dot3]
    have h3 : Real.sqrt (1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
    rw [h1, h2, div_eq_iff (mul_pos hρ hpos).ne']
    field_simp
    linear_combination -h3
  simp_rw [hint]
  rw [intervalIntegral.integral_const, AddCircle.equivAddCircle_apply_mk]
  congr 1
  simp
  field_simp
  ring

end Published3.SolidAngle
